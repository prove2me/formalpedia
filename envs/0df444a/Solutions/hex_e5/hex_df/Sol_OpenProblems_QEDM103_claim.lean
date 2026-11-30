-- Prove2me | solution 1 for OpenProblems.QEDM103.claim
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @furkandotpy
-- created : 2026-11-28T16:30:52.554367+00:00
-- url     : https://prove2.me/submissions/d77937e0-69ab-41cc-a037-5d1f3c407506
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_19.hex_fa.Def_QED_M103
import Theorems.hex_e5.hex_b5.Thm_OpenProblems_QEDM103_bounded_ratio_construction

open OpenProblems.QEDM103

/-- Padding with isolated vertices: a `C₈`-free graph on `Fin m` with `m ≤ n` yields a
`C₈`-free graph on `Fin n` with the same number of edges (its image under `Fin.castLE`). -/
private lemma pad_graph {m n : ℕ} (hmn : m ≤ n) (G : SimpleGraph (Fin m)) (hG : ¬ HasC8 G) :
    ∃ G' : SimpleGraph (Fin n), ¬ HasC8 G' ∧ G'.edgeSet.ncard = G.edgeSet.ncard := by
  let f : Fin m ↪ Fin n := ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
  refine ⟨G.map f, ?_, ?_⟩
  · rintro ⟨g, hg_inj, hg_adj⟩
    -- every vertex of the 8-cycle is an endpoint of an edge of `G.map f`, so lies in `range f`
    have hrange : ∀ i : Fin 8, ∃ x : Fin m, f x = g i := by
      intro i
      obtain ⟨u', v', -, hu, -⟩ := (SimpleGraph.map_adj f G _ _).1 (hg_adj i)
      exact ⟨u', hu⟩
    choose x hx using hrange
    -- pull the cycle back along the injective map `f`
    refine hG ⟨x, ?_, ?_⟩
    · intro i j hij
      apply hg_inj
      rw [← hx i, ← hx j, hij]
    · intro i
      obtain ⟨u', v', huv, hu, hv⟩ := (SimpleGraph.map_adj f G _ _).1 (hg_adj i)
      have h1 : u' = x i := f.injective (hu.trans (hx i).symm)
      have h2 : v' = x (i + 1) := f.injective (hv.trans (hx (i + 1)).symm)
      rw [← h1, ← h2]
      exact huv
  · rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]

theorem solution : OpenProblems.QEDM103.Claim := by
  obtain ⟨c, hc, K, hK, M₀, hM⟩ := bounded_ratio_construction
  have hKpos : 0 < K := hK
  have hKreal : (0 : ℝ) < 2 * (K : ℝ) := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hDpos : 0 < (2 * (K : ℝ)) ^ ((5 : ℝ) / 4) := Real.rpow_pos_of_pos hKreal _
  unfold Claim
  refine ⟨c / (2 * (K : ℝ)) ^ ((5 : ℝ) / 4), div_pos hc hDpos, K * (M₀ + 1), fun n hn => ?_⟩
  -- use the order `m ∈ [⌊n/K⌋, K⌊n/K⌋] ⊆ [n/(2K), n]` supplied by the lemma
  have hM_ge : M₀ + 1 ≤ n / K :=
    (Nat.le_div_iff_mul_le hKpos).2 (by rw [Nat.mul_comm]; exact hn)
  obtain ⟨m, hMm, hmK, G, hG, hedges⟩ := hM (n / K) (by omega)
  have hmn : m ≤ n := le_trans hmK (Nat.mul_div_le n K)
  obtain ⟨G', hG', hcard⟩ := pad_graph hmn G hG
  refine ⟨G', hG', ?_⟩
  rw [hcard]
  -- `n = K⌊n/K⌋ + r` with `r < K ≤ K⌊n/K⌋`, hence `n ≤ 2Km`
  have hn2 : n ≤ 2 * K * m := by
    have h1 := Nat.div_add_mod n K
    have h2 := Nat.mod_lt n hKpos
    have h3 : K * 1 ≤ K * (n / K) := Nat.mul_le_mul_left K (by omega)
    have h4 : K * (n / K) ≤ K * m := Nat.mul_le_mul_left K hMm
    nlinarith
  have hn2' : (n : ℝ) ≤ 2 * (K : ℝ) * (m : ℝ) := by exact_mod_cast hn2
  have hpow : (n : ℝ) ^ ((5 : ℝ) / 4) ≤ (2 * (K : ℝ)) ^ ((5 : ℝ) / 4) * (m : ℝ) ^ ((5 : ℝ) / 4) := by
    rw [← Real.mul_rpow (x := 2 * (K : ℝ)) (y := (m : ℝ)) hKreal.le (Nat.cast_nonneg m)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg n) hn2' (by norm_num)
  calc c / (2 * (K : ℝ)) ^ ((5 : ℝ) / 4) * (n : ℝ) ^ ((5 : ℝ) / 4)
      ≤ c / (2 * (K : ℝ)) ^ ((5 : ℝ) / 4) *
          ((2 * (K : ℝ)) ^ ((5 : ℝ) / 4) * (m : ℝ) ^ ((5 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hpow (div_pos hc hDpos).le
    _ = c * (m : ℝ) ^ ((5 : ℝ) / 4) := by
        rw [← mul_assoc, div_mul_cancel₀ c hDpos.ne']
    _ ≤ (G.edgeSet.ncard : ℝ) := hedges
