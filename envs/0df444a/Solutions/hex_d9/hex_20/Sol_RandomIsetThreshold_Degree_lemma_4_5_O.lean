-- Prove2me | solution 1 for RandomIsetThreshold.Degree.lemma_4_5_O
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:27:28.990138+00:00
-- url     : https://prove2.me/submissions/85d6f581-b642-4e51-b1d2-0ff2036e888f

import Mathlib
import Definitions.hex_94.hex_58.Def_RandomIsetThreshold_Degree_ResamplingPath
import Theorems.hex_3b.hex_43.Thm_RandomIsetThreshold_Degree_claim_4_7
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45MO
variable {n r : ℕ}
lemma bern_false (p : unitInterval) :
    ProbabilityTheory.bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p:ℝ)) := by
  simp only [ProbabilityTheory.bernoulliMeasure, Measure.coe_add, Measure.coe_smul, Pi.add_apply,
    Pi.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton false)]
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp only [Set.mem_singleton_iff, Bool.true_eq_false, not_false_eq_true,
    Set.indicator_of_notMem, smul_zero, zero_add]
  rw [ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.ofReal, ENNReal.coe_inj]
  ext
  simp only [unitInterval.toNNReal, unitInterval.coe_symm_eq, Real.coe_toNNReal _ (sub_nonneg.2 p.2.2)]
  rfl
def lastMask (y : ℕ → Cube n r) (e : Edge n r) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if y (i + 1) e then i + 1 else lastMask y e i
lemma pathGraph_apply (z : PathSample n r) (e : Edge n r) :
    ∀ i, pathGraph z i e = z.1 (lastMask z.2 e i) e
  | 0 => rfl
  | i + 1 => by
    simp only [pathGraph, resample, lastMask]
    split_ifs with h
    · rfl
    · exact pathGraph_apply z e i
lemma pathGraph_congr (z z' : PathSample n r) :
    ∀ i, (∀ j ≤ i, z.1 j = z'.1 j ∧ z.2 j = z'.2 j) → pathGraph z i = pathGraph z' i
  | 0, h => by simp only [pathGraph]; exact (h 0 le_rfl).1
  | i + 1, h => by
    simp only [pathGraph]
    rw [pathGraph_congr z z' i (fun j hj => h j (by omega)), (h (i+1) le_rfl).1, (h (i+1) le_rfl).2]
lemma measurable_pathGraph (i : ℕ) : Measurable (fun z : PathSample n r => pathGraph z i) := by
  classical
  let R : PathSample n r → ((Finset.range (i+1)) → Cube n r) × ((Finset.range (i+1)) → Cube n r) :=
    fun z => ((Finset.range (i+1)).restrict z.1, (Finset.range (i+1)).restrict z.2)
  have hR : Measurable R := by
    refine Measurable.prodMk ?_ ?_
    · exact (Finset.measurable_restrict _).comp measurable_fst
    · exact (Finset.measurable_restrict _).comp measurable_snd
  let ext : ((Finset.range (i+1)) → Cube n r) → ℕ → Cube n r :=
    fun a j => if h : j ∈ Finset.range (i+1) then a ⟨j, h⟩ else fun _ => false
  let Φ : ((Finset.range (i+1)) → Cube n r) × ((Finset.range (i+1)) → Cube n r) → Cube n r :=
    fun w => pathGraph (ext w.1, ext w.2) i
  have hΦ : Measurable Φ := Measurable.of_discrete
  have : (fun z : PathSample n r => pathGraph z i) = Φ ∘ R := by
    funext z
    simp only [Function.comp, Φ, R]
    apply pathGraph_congr
    intro j hj
    have hj' : j ∈ Finset.range (i+1) := Finset.mem_range.2 (by omega)
    simp only [ext, Finset.restrict, dif_pos hj']
    exact ⟨trivial, trivial⟩
  rw [this]; exact hΦ.comp hR
lemma graphLaw_allFalse (p : unitInterval) (E : Finset (Edge n r)) :
    graphLaw n r p {g | ∀ e ∈ E, g e = false} = ENNReal.ofReal (1 - (p:ℝ)) ^ E.card := by
  classical
  have hset : {g : Cube n r | ∀ e ∈ E, g e = false} =
      Set.univ.pi (fun e => if e ∈ E then ({false} : Set Bool) else Set.univ) := by
    ext g; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h e; split_ifs with he
      · exact h e he
      · trivial
    · intro h e he; have := h e; rw [if_pos he] at this; exact this
  rw [hset, graphLaw, Measure.pi_pi]
  rw [show (∏ i : Edge n r, (ProbabilityTheory.bernoulliMeasure true false p)
      (if i ∈ E then ({false} : Set Bool) else Set.univ)) =
      ∏ i : Edge n r, (if i ∈ E then ENNReal.ofReal (1 - (p:ℝ)) else 1) from ?_]
  · rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  · refine Finset.prod_congr rfl (fun e _ => ?_)
    split_ifs
    · exact bern_false p
    · exact measure_univ
theorem pathLaw_edges_absent (p τ : unitInterval) (E : Finset (Edge n r)) (t : Edge n r → ℕ) :
    pathLaw n r p τ {z | ∀ e ∈ E, pathGraph z (t e) e = false} =
      ENNReal.ofReal (1 - (p:ℝ)) ^ E.card := by
  classical
  have hmeas : MeasurableSet {z : PathSample n r | ∀ e ∈ E, pathGraph z (t e) e = false} := by
    have : {z : PathSample n r | ∀ e ∈ E, pathGraph z (t e) e = false} =
        ⋂ e ∈ E, (fun z => pathGraph z (t e)) ⁻¹' {g | g e = false} := by
      ext z; simp
    rw [this]
    exact Finset.measurableSet_biInter _ (fun e _ =>
      (measurable_pathGraph (t e)) MeasurableSet.of_discrete)
  rw [pathLaw, Measure.prod_apply_symm hmeas]
  have key : ∀ y : ℕ → Cube n r,
      Measure.infinitePi (fun _ : ℕ => graphLaw n r p)
        ((fun x => (x, y)) ⁻¹' {z : PathSample n r | ∀ e ∈ E, pathGraph z (t e) e = false}) =
      ENNReal.ofReal (1 - (p:ℝ)) ^ E.card := by
    intro y
    let σ : Edge n r → ℕ := fun e => lastMask y e (t e)
    let J : Finset ℕ := E.image σ
    have hset : ((fun x => (x, y)) ⁻¹' {z : PathSample n r | ∀ e ∈ E, pathGraph z (t e) e = false}) =
        (J : Set ℕ).pi (fun j => {g : Cube n r | ∀ e ∈ E.filter (fun e => σ e = j), g e = false}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_setOf_eq, pathGraph_apply, Set.mem_pi, Finset.coe_image,
        Set.mem_image, Finset.mem_coe, Finset.mem_filter, J]
      constructor
      · rintro h j ⟨e0, -, -⟩ e ⟨he, hj⟩
        rw [← hj]; exact h e he
      · intro h e he
        exact h (σ e) ⟨e, he, rfl⟩ e ⟨he, rfl⟩
    rw [hset, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    simp_rw [graphLaw_allFalse]
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.card_eq_sum_card_fiberwise]
    intro e he; exact Finset.mem_coe.2 (Finset.mem_image_of_mem σ he)
  simp_rw [key]
  simp
theorem section_le_of_subset {Ω : Type*} [MeasurableSpace Ω] (p : unitInterval) (κ : ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set (PathSample n r × Ω))
    (S : Set (PathSample n r)) (hAS : ∀ z ∈ A, z.1 ∈ S) (x : ℝ) (hx : 0 ≤ x)
    (hS : ensembleLaw n r p κ S ≤ ENNReal.ofReal x) :
    sectionProbability (n := n) (r := r) p κ μ A ≤ x := by
  unfold sectionProbability
  rw [measureReal_def]
  apply ENNReal.toReal_le_of_le_ofReal hx
  calc ((ensembleLaw n r p κ).prod μ) A ≤ ((ensembleLaw n r p κ).prod μ) (S ×ˢ Set.univ) :=
        measure_mono (fun z hz => ⟨hAS z hz, trivial⟩)
    _ = ensembleLaw n r p κ S := by rw [Measure.prod_prod]; simp
    _ ≤ _ := hS
end L45MO
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45MO
lemma pow29 : ∀ k : ℕ, ((k:ℝ) + 2) * ((k:ℝ) + 4) + 1/10 ≤ (29/10 : ℝ) ^ (k + 2)
  | 0 => by norm_num
  | k + 1 => by
    have ih := pow29 k
    push_cast
    rw [pow_succ]
    nlinarith
lemma core44 (k : ℕ) (ℓ lb L : ℝ) (hℓ : 0 ≤ ℓ) (hL : 10 * ((k:ℝ) + 2) ≤ L)
    (hrel : L ^ (k + 1) * lb = (Nat.factorial k : ℝ) * ℓ) (N : ℕ)
    (hN1 : 3 * L ≤ N) (hN2 : (N:ℝ) ≤ 3 * L + 1) :
    (N:ℝ) * ℓ / ((k:ℝ) + 1) + ℓ * L ≤ lb * (N.choose (k + 2) : ℝ) := by
  have hLpos : 0 < L := by nlinarith
  have hkN : k + 2 ≤ N + 1 := by
    have : ((k:ℝ) + 2) ≤ N := by nlinarith
    have h2 : ((k + 2 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have h1 : ((N + 1 - (k + 2) : ℕ) : ℝ) ^ (k + 2) ≤
      (Nat.factorial (k + 2) : ℝ) * (N.choose (k + 2) : ℝ) := by
    have := Nat.pow_sub_le_descFactorial N (k + 2)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have hx : ((N + 1 - (k + 2) : ℕ) : ℝ) = (N:ℝ) + 1 - ((k:ℝ) + 2) := by
    rw [Nat.cast_sub hkN]; push_cast; ring
  rw [hx] at h1
  set x : ℝ := (N:ℝ) + 1 - ((k:ℝ) + 2) with hxdef
  have hx29 : 29/10 * L ≤ x := by nlinarith
  have hxpow : (29/10 * L) ^ (k + 2) ≤ x ^ (k + 2) :=
    pow_le_pow_left₀ (by nlinarith) hx29 _
  have hfac : (Nat.factorial (k + 2) : ℝ) = ((k:ℝ) + 2) * ((k:ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hkf : 0 < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hLk : 0 < L ^ (k + 1) := pow_pos hLpos _
  have hC : 0 ≤ (N.choose (k + 2) : ℝ) := by positivity
  have hp29 := pow29 k
  have hkey : L ^ (k + 1) * (((k:ℝ) + 2) * N + ((k:ℝ) + 2) * ((k:ℝ) + 1) * L) ≤ x ^ (k + 2) := by
    have e1 : (29/10 * L) ^ (k + 2) = (29/10 : ℝ) ^ (k + 2) * (L ^ (k + 1) * L) := by
      rw [mul_pow, ← pow_succ]
    have hb : ((k:ℝ) + 2) * N + ((k:ℝ) + 2) * ((k:ℝ) + 1) * L ≤
        (((k:ℝ) + 2) * ((k:ℝ) + 4) + 1/10) * L := by nlinarith
    calc L ^ (k + 1) * (((k:ℝ) + 2) * N + ((k:ℝ) + 2) * ((k:ℝ) + 1) * L)
        ≤ L ^ (k + 1) * ((((k:ℝ) + 2) * ((k:ℝ) + 4) + 1/10) * L) :=
          mul_le_mul_of_nonneg_left hb hLk.le
      _ ≤ L ^ (k + 1) * ((29/10 : ℝ) ^ (k + 2) * L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp29 hLpos.le) hLk.le
      _ = (29/10 * L) ^ (k + 2) := by rw [e1]; ring
      _ ≤ x ^ (k + 2) := hxpow
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have goal' : ((N:ℝ) * ℓ / ((k:ℝ) + 1) + ℓ * L) * (((k:ℝ) + 2) * ((k:ℝ) + 1) * (Nat.factorial k : ℝ) * L ^ (k + 1))
      ≤ lb * (N.choose (k + 2) : ℝ) * (((k:ℝ) + 2) * ((k:ℝ) + 1) * (Nat.factorial k : ℝ) * L ^ (k + 1)) := by
    have lhs : ((N:ℝ) * ℓ / ((k:ℝ) + 1) + ℓ * L) * (((k:ℝ) + 2) * ((k:ℝ) + 1) * (Nat.factorial k : ℝ) * L ^ (k + 1))
        = (Nat.factorial k : ℝ) * ℓ * (L ^ (k + 1) * (((k:ℝ) + 2) * N + ((k:ℝ) + 2) * ((k:ℝ) + 1) * L)) := by
      field_simp
    have rhs : lb * (N.choose (k + 2) : ℝ) * (((k:ℝ) + 2) * ((k:ℝ) + 1) * (Nat.factorial k : ℝ) * L ^ (k + 1))
        = (L ^ (k + 1) * lb) * ((Nat.factorial (k + 2) : ℝ) * (N.choose (k + 2) : ℝ)) := by
      rw [hfac]; ring
    rw [lhs, rhs, hrel]
    have : (Nat.factorial k : ℝ) * ℓ * (L ^ (k + 1) * (((k:ℝ) + 2) * N + ((k:ℝ) + 2) * ((k:ℝ) + 1) * L))
        ≤ (Nat.factorial k : ℝ) * ℓ * x ^ (k + 2) :=
      mul_le_mul_of_nonneg_left hkey (by positivity)
    calc _ ≤ (Nat.factorial k : ℝ) * ℓ * x ^ (k + 2) := this
      _ ≤ (Nat.factorial k : ℝ) * ℓ * ((Nat.factorial (k + 2) : ℝ) * (N.choose (k + 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  exact le_of_mul_le_mul_right goal' (by positivity)
lemma choose_le_exp (n N : ℕ) (hN : 0 < N) :
    (n.choose N : ℝ) ≤ ((n:ℝ) * Real.exp 1 / N) ^ N := by
  have h1 : (n.choose N : ℝ) ≤ (n:ℝ) ^ N / (Nat.factorial N : ℝ) := Nat.choose_le_pow_div N n
  have h2 : (N:ℝ) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp N := Real.pow_div_factorial_le_exp _ (by positivity) N
  have hf : 0 < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have h3 : (N:ℝ) ^ N ≤ Real.exp N * (Nat.factorial N : ℝ) := by
    rwa [div_le_iff₀ hf] at h2
  calc (n.choose N : ℝ) ≤ (n:ℝ) ^ N / (Nat.factorial N : ℝ) := h1
    _ ≤ ((n:ℝ) * Real.exp 1 / N) ^ N := by
      rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one, div_le_div_iff₀ hf (by positivity)]
      calc (n:ℝ) ^ N * (N:ℝ) ^ N ≤ (n:ℝ) ^ N * (Real.exp N * (Nat.factorial N : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
lemma regime_basic (n r : ℕ) (hr : 2 ≤ r) (p : unitInterval) (d ξ : ℝ) (hd : Real.exp 1 ≤ d)
    (hn : 1 ≤ n) (hreg : Regime n r p d ξ) :
    0 < (p:ℝ) ∧ (p:ℝ) < 1 ∧ Real.exp 1 ≤ (n:ℝ) ^ (r - 1) * (p:ℝ) := by
  obtain ⟨h1, h2⟩ := hreg
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) ^ (r - 1) := pow_pos hn' _
  have hd0 : 0 < d := lt_of_lt_of_le (Real.exp_pos 1) hd
  have hp0 : 0 < (p:ℝ) := lt_of_lt_of_le (div_pos hd0 hnp) h1
  refine ⟨hp0, ?_, ?_⟩
  · have : 0 < Real.rpow (n:ℝ) (-ξ) := Real.rpow_pos_of_pos hn' _
    linarith
  · rw [div_le_iff₀ hnp] at h1; linarith
lemma scale_rel (n r : ℕ) (hr : 2 ≤ r) (p : unitInterval) (hp0 : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1)
    (hℓ : 1 ≤ (n:ℝ) ^ (r - 1) * (p:ℝ)) :
    scale n r p ^ (r - 1) * (-Real.log (1 - (p:ℝ))) =
      (Nat.factorial (r - 2) : ℝ) * Real.log ((n:ℝ) ^ (r - 1) * (p:ℝ)) := by
  have hlb : 0 < -Real.log (1 - (p:ℝ)) := by
    have : Real.log (1 - (p:ℝ)) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  have hA : 0 ≤ (Nat.factorial (r - 2) : ℝ) * Real.log ((n:ℝ) ^ (r - 1) * (p:ℝ)) / (-Real.log (1 - (p:ℝ))) :=
    div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hℓ)) hlb.le
  have hr1 : ((r:ℝ) - 1) = ((r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; simp
  have hne : (r - 1 : ℕ) ≠ 0 := by omega
  unfold scale
  rw [show Real.rpow = (fun x y : ℝ => x ^ y) from rfl]
  simp only
  rw [← Real.rpow_natCast, ← Real.rpow_mul hA, hr1, one_div, inv_mul_cancel₀ (by exact_mod_cast hne),
    Real.rpow_one, div_mul_cancel₀ _ hlb.ne']
end L45MO
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45MO
def edgesIn {n r : ℕ} (J : Finset (Fin n)) : Finset (Edge n r) :=
  Finset.univ.filter (fun e : Edge n r => e.val ⊆ J)
lemma card_edgesIn {n r : ℕ} (J : Finset (Fin n)) : (edgesIn (r := r) J).card = J.card.choose r := by
  classical
  rw [← Finset.card_powersetCard, ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext s
  simp only [edgesIn, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.subtype_apply, Finset.mem_powersetCard]
  constructor
  · rintro ⟨e, he, rfl⟩; exact ⟨he, e.2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨s, h2⟩, h1, rfl⟩
lemma np_rpow (n r : ℕ) (hr : 2 ≤ r) (p : ℝ) (hp : 0 < p) (hn : 1 ≤ n) :
    (n:ℝ) * Real.rpow p (1 / ((r:ℝ) - 1)) =
      Real.exp (Real.log ((n:ℝ) ^ (r - 1) * p) / ((r:ℝ) - 1)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr1 : ((r:ℝ) - 1) = ((r - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
  have hne : (r - 1 : ℕ) ≠ 0 := by omega
  have hpos : 0 < (n:ℝ) ^ (r - 1) * p := mul_pos (pow_pos hn' _) hp
  rw [show Real.log ((n:ℝ) ^ (r - 1) * p) / ((r:ℝ) - 1) =
    Real.log ((n:ℝ) ^ (r - 1) * p) * (1 / ((r:ℝ) - 1)) by ring, ← Real.rpow_def_of_pos hpos]
  rw [show Real.rpow = (fun x y : ℝ => x ^ y) from rfl]
  simp only
  rw [Real.mul_rpow (by positivity) hp.le, hr1, one_div, Real.pow_rpow_inv_natCast hn'.le hne]
lemma term44 (n r : ℕ) (hr : 2 ≤ r) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hn : 1 ≤ n)
    (L : ℝ) (hrel : L ^ (r - 1) * (-Real.log (1 - p)) =
      (Nat.factorial (r - 2) : ℝ) * Real.log ((n:ℝ) ^ (r - 1) * p))
    (hℓ : 0 ≤ Real.log ((n:ℝ) ^ (r - 1) * p))
    (hL1 : 10 * (r:ℝ) ≤ L) (hL2 : Real.exp 1 ≤ L * Real.rpow p (1 / ((r:ℝ) - 1)))
    (N : ℕ) (hN1 : 3 * L ≤ N) (hN2 : (N:ℝ) ≤ 3 * L + 1) :
    (n.choose N : ℝ) * (1 - p) ^ (N.choose r) ≤
      Real.exp (-Real.log ((n:ℝ) ^ (r - 1) * p) * L) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  set ℓ := Real.log ((n:ℝ) ^ (k + 2 - 1) * p) with hℓdef
  set lb := -Real.log (1 - p) with hlbdef
  set c := Real.rpow p (1 / (((k + 2 : ℕ) : ℝ) - 1)) with hcdef
  have hLpos : 0 < L := by have : (0:ℝ) ≤ k := by positivity
                           push_cast at hL1; linarith
  have hNpos : (0:ℝ) < N := by linarith
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hrel' : L ^ (k + 1) * lb = (Nat.factorial k : ℝ) * ℓ := by
    have := hrel; simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at this
    simpa [hℓdef, show k + 2 - 1 = k + 1 by omega] using this
  have hcore := core44 k ℓ lb L hℓ (by push_cast at hL1; linarith) hrel' N hN1 hN2
  have hch := choose_le_exp n N hN0
  have hnc : (n:ℝ) * c = Real.exp (ℓ / (((k + 2 : ℕ) : ℝ) - 1)) := np_rpow n (k + 2) hr p hp0 hn
  have hcpos : 0 < c := Real.rpow_pos_of_pos hp0 _
  have hbase : (n:ℝ) * Real.exp 1 / N ≤ Real.exp (ℓ / (((k + 2 : ℕ) : ℝ) - 1)) := by
    rw [← hnc, div_le_iff₀ hNpos]
    have : Real.exp 1 ≤ c * N := by nlinarith
    nlinarith [show (0:ℝ) ≤ n by positivity]
  have h1 : (n.choose N : ℝ) ≤ Real.exp (N * (ℓ / (((k + 2 : ℕ) : ℝ) - 1))) := by
    rw [Real.exp_nat_mul]
    exact le_trans hch (pow_le_pow_left₀ (by positivity) hbase N)
  have h2 : (1 - p) ^ (N.choose (k + 2)) = Real.exp (-(lb * (N.choose (k + 2) : ℝ))) := by
    rw [hlbdef, show -(-Real.log (1 - p) * (N.choose (k + 2) : ℝ)) =
      (N.choose (k + 2) : ℝ) * Real.log (1 - p) by ring, Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [h2]
  calc (n.choose N : ℝ) * Real.exp (-(lb * (N.choose (k + 2) : ℝ)))
      ≤ Real.exp (N * (ℓ / (((k + 2 : ℕ) : ℝ) - 1))) * Real.exp (-(lb * (N.choose (k + 2) : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (N * (ℓ / (((k + 2 : ℕ) : ℝ) - 1)) - lb * (N.choose (k + 2) : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-ℓ * L) := by
        apply Real.exp_le_exp.2
        have : (((k + 2 : ℕ) : ℝ) - 1) = (k:ℝ) + 1 := by push_cast; ring
        rw [this]
        have e : (N:ℝ) * (ℓ / ((k:ℝ) + 1)) = (N:ℝ) * ℓ / ((k:ℝ) + 1) := by ring
        rw [e]; linarith
end L45MO
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45MO
lemma horizon_facts (n r : ℕ) (p : unitInterval) (ε κ : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (hκ : 0 < κ ∧ κ < 1 / Real.exp 1) (hp0 : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1) (hL : 0 < scale n r p) :
    1 ≤ blockLength n r p κ ∧ 192 ≤ blockCount ε ∧ 2 ≤ horizon n r p ε κ := by
  have hK : (192:ℝ) ≤ blockCount ε := by
    unfold blockCount
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ (pow_pos hε.1 2)]
    nlinarith
  have hK' : 192 ≤ blockCount ε := by exact_mod_cast hK
  have hκ1 : 1 < 1 / κ := by
    rw [lt_div_iff₀ hκ.1]
    have : 1 / Real.exp 1 < 1 := by
      rw [div_lt_one (Real.exp_pos 1)]; exact Real.one_lt_exp_iff.2 one_pos
    linarith
  have hτ : 0 < noiseRate n r p κ := by
    unfold noiseRate
    exact div_pos (Real.log_pos hκ1) (mul_pos hp0 (pow_pos hL _))
  have hm : 1 ≤ blockLength n r p κ := by
    unfold blockLength
    rw [Nat.one_le_ceil_iff]
    refine div_pos (Real.log_pos ?_) hτ
    rw [lt_div_iff₀ (by linarith)]
    have := Real.add_one_le_exp 1
    nlinarith
  refine ⟨hm, hK', ?_⟩
  unfold horizon
  nlinarith
end L45MO
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45MO
section Counting
variable {α : Type*} [DecidableEq α]
def Uu {k : ℕ} (S : Fin (k + 1) → Finset α) (i : Fin (k + 1)) : Finset α :=
  (Finset.univ.filter (fun j => j < i)).biUnion S
def Valid (P0 : Finset α → Prop) (P : Finset α → Finset α → Prop) {k : ℕ}
    (S : Fin (k + 1) → Finset α) : Prop :=
  P0 (S 0) ∧ ∀ i : Fin (k + 1), 0 < i.val → P (Uu S i) (S i)
open Classical in
noncomputable def wt (g : Finset α → Finset α → ℝ) {k : ℕ} (S : Fin (k + 1) → Finset α) : ℝ :=
  ∏ i : Fin (k + 1), if 0 < i.val then g (Uu S i) (S i) else 1
lemma Uu_snoc_castSucc {k : ℕ} (S : Fin (k + 1) → Finset α) (s : Finset α) (i : Fin (k + 1)) :
    Uu (Fin.snoc S s : Fin (k + 2) → Finset α) i.castSucc = Uu S i := by
  ext x
  simp only [Uu, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hx⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (by simp [Fin.lt_def])
    | cast j =>
      rw [Fin.snoc_castSucc] at hx
      exact ⟨j, Fin.castSucc_lt_castSucc_iff.1 hj, hx⟩
  · rintro ⟨j, hj, hx⟩
    exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.2 hj, by rw [Fin.snoc_castSucc]; exact hx⟩
lemma Uu_snoc_last {k : ℕ} (S : Fin (k + 1) → Finset α) (s : Finset α) :
    Uu (Fin.snoc S s : Fin (k + 2) → Finset α) (Fin.last (k + 1)) = Finset.univ.biUnion S := by
  ext x
  simp only [Uu, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hx⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (lt_irrefl _)
    | cast j => rw [Fin.snoc_castSucc] at hx; exact ⟨j, hx⟩
  · rintro ⟨j, hx⟩
    exact ⟨j.castSucc, Fin.castSucc_lt_last j, by rw [Fin.snoc_castSucc]; exact hx⟩
lemma Valid_snoc (P0 : Finset α → Prop) (P : Finset α → Finset α → Prop) {k : ℕ}
    (S : Fin (k + 1) → Finset α) (s : Finset α) :
    Valid P0 P (Fin.snoc S s : Fin (k + 2) → Finset α) ↔
      Valid P0 P S ∧ P (Finset.univ.biUnion S) s := by
  unfold Valid
  have h0 : (Fin.snoc S s : Fin (k + 2) → Finset α) 0 = S 0 := by
    have : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    rw [this, Fin.snoc_castSucc]
  rw [h0, Fin.forall_fin_succ']
  simp only [Fin.val_castSucc, Uu_snoc_castSucc, Fin.snoc_castSucc, Fin.val_last, Uu_snoc_last,
    Fin.snoc_last]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3 (by omega)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun _ => h3⟩
lemma wt_snoc (g : Finset α → Finset α → ℝ) {k : ℕ} (S : Fin (k + 1) → Finset α) (s : Finset α) :
    wt g (Fin.snoc S s : Fin (k + 2) → Finset α) = wt g S * g (Finset.univ.biUnion S) s := by
  classical
  unfold wt
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Uu_snoc_castSucc, Fin.snoc_castSucc, Fin.val_last, Uu_snoc_last,
    Fin.snoc_last]
  rw [if_pos (by omega)]
lemma wt_nonneg (g : Finset α → Finset α → ℝ) (hg : ∀ U s, 0 ≤ g U s) {k : ℕ}
    (S : Fin (k + 1) → Finset α) : 0 ≤ wt g S := by
  classical
  unfold wt
  exact Finset.prod_nonneg fun i _ => by split_ifs; exacts [hg _ _, zero_le_one]
open Classical in
theorem count_le [Fintype α] (P0 : Finset α → Prop) (P : Finset α → Finset α → Prop)
    (g : Finset α → Finset α → ℝ) (hg : ∀ U s, 0 ≤ g U s) (Y X : ℝ) (hX0 : 0 ≤ X)
    (hY : (∑ s : Finset α, if P0 s then (1:ℝ) else 0) ≤ Y)
    (hX : ∀ U, (∑ s : Finset α, if P U s then g U s else 0) ≤ X) :
    ∀ k : ℕ, (∑ S : Fin (k + 1) → Finset α, if Valid P0 P S then wt g S else 0) ≤ Y * X ^ k
  | 0 => by
    rw [pow_zero, mul_one]
    refine le_trans (le_of_eq ?_) hY
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Finset α)) _ _ (fun S => ?_)
    have hw : wt g S = 1 := by
      unfold wt; exact Finset.prod_eq_one fun i _ => by
        rw [if_neg (by have := i.2; omega)]
    have hv : Valid P0 P S ↔ P0 (S 0) := by
      unfold Valid
      exact ⟨fun h => h.1, fun h => ⟨h, fun i hi => absurd hi (by have := i.2; omega)⟩⟩
    simp only [hw, Equiv.funUnique_apply]
    by_cases h : P0 (S 0)
    · rw [if_pos (hv.2 h), if_pos]; exact h
    · rw [if_neg (fun h' => h (hv.1 h')), if_neg]; exact h
  | k + 1 => by
    have ih := count_le P0 P g hg Y X hX0 hY hX k
    rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ => Finset α))
      (fun w => if Valid P0 P (Fin.snoc w.2 w.1 : Fin (k + 2) → Finset α)
        then wt g (Fin.snoc w.2 w.1 : Fin (k + 2) → Finset α) else 0) _ (fun w => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc (∑ S : Fin (k + 1) → Finset α, ∑ s : Finset α,
          if Valid P0 P (Fin.snoc S s : Fin (k + 2) → Finset α)
          then wt g (Fin.snoc S s : Fin (k + 2) → Finset α) else 0)
        = ∑ S : Fin (k + 1) → Finset α, (if Valid P0 P S then wt g S else 0) *
            (∑ s : Finset α, if P (Finset.univ.biUnion S) s then g (Finset.univ.biUnion S) s else 0) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [Valid_snoc, wt_snoc]
          by_cases h1 : Valid P0 P S <;> by_cases h2 : P (Finset.univ.biUnion S) s <;> simp [h1, h2]
      _ ≤ ∑ S : Fin (k + 1) → Finset α, (if Valid P0 P S then wt g S else 0) * X := by
          refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hX _) ?_
          split_ifs; exacts [wt_nonneg g hg S, le_rfl]
      _ = (∑ S : Fin (k + 1) → Finset α, if Valid P0 P S then wt g S else 0) * X := by
          rw [Finset.sum_mul]
      _ ≤ Y * X ^ k * X := mul_le_mul_of_nonneg_right ih hX0
      _ = Y * X ^ (k + 1) := by ring
end Counting
section Edges
variable {n r : ℕ}
def Efresh (s U : Finset (Fin n)) : Finset (Edge n r) :=
  Finset.univ.filter (fun e : Edge n r => e.val ⊆ s ∧ (e.val \ U).card = 1)
lemma Efresh_disj (s s' U U' : Finset (Fin n)) (h : s ⊆ U') :
    Disjoint (Efresh (r := r) s U) (Efresh (r := r) s' U') := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [Efresh, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
  have : e.val \ U' = ∅ := Finset.sdiff_eq_empty_iff_subset.2 (he.1.trans h)
  rw [this] at he'; simp at he'
lemma card_Efresh (hr : 1 ≤ r) (s U : Finset (Fin n)) :
    (s \ U).card * (s ∩ U).card.choose (r - 1) ≤ (Efresh (r := r) s U).card := by
  classical
  have hprod : ((s \ U) ×ˢ (Finset.powersetCard (r - 1) (s ∩ U))).card =
      (s \ U).card * (s ∩ U).card.choose (r - 1) := by
    rw [Finset.card_product, Finset.card_powersetCard]
  rw [← hprod, ← Finset.card_map (Function.Embedding.subtype _)]
  have hinj : Set.InjOn (fun w : Fin n × Finset (Fin n) => insert w.1 w.2)
      ((s \ U) ×ˢ (Finset.powersetCard (r - 1) (s ∩ U)) : Finset _) := by
    rintro ⟨v, O⟩ hw ⟨v', O'⟩ hw' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_sdiff,
      Finset.mem_powersetCard] at hw hw'
    simp only at heq
    have hO : O ⊆ U := fun x hx => (Finset.mem_inter.1 (hw.2.1 hx)).2
    have hO' : O' ⊆ U := fun x hx => (Finset.mem_inter.1 (hw'.2.1 hx)).2
    have hv : v = v' := by
      have : v ∈ insert v' O' := heq ▸ Finset.mem_insert_self v O
      rcases Finset.mem_insert.1 this with h | h
      · exact h
      · exact absurd (hO' h) hw.1.2
    subst hv
    have e1 : O = (insert v O).filter (· ∈ U) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro hx; exact ⟨Or.inr hx, hO hx⟩
      · rintro ⟨h | h, hu⟩
        · exact absurd (h ▸ hu) hw.1.2
        · exact h
    have e2 : O' = (insert v O').filter (· ∈ U) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro hx; exact ⟨Or.inr hx, hO' hx⟩
      · rintro ⟨h | h, hu⟩
        · exact absurd (h ▸ hu) hw.1.2
        · exact h
    simp only [Prod.mk.injEq, true_and]
    rw [e1, e2, heq]
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_sdiff, Finset.mem_powersetCard] at hx
  obtain ⟨⟨v, O⟩, ⟨⟨hvs, hvU⟩, hOs, hOc⟩, rfl⟩ := hx
  have hvO : v ∉ O := fun h => hvU (Finset.mem_inter.1 (hOs h)).2
  have hcard : (insert v O).card = r := by
    rw [Finset.card_insert_of_notMem hvO, hOc]; omega
  simp only [Finset.mem_map, Efresh, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.subtype_apply]
  refine ⟨⟨insert v O, hcard⟩, ⟨?_, ?_⟩, rfl⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with h | h
    · exact h ▸ hvs
    · exact (Finset.mem_inter.1 (hOs h)).1
  · have : (insert v O) \ U = {v} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, hu⟩
        · exact h
        · exact absurd ((Finset.mem_inter.1 (hOs h)).2) hu
      · rintro rfl; exact ⟨Or.inl rfl, hvU⟩
    simp only at this ⊢
    rw [this, Finset.card_singleton]
end Edges
end L45MO
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45MO
open Classical in
lemma sum_card_window (n : ℕ) (cond : ℕ → Prop) (h : ℕ → ℝ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcA : ∀ a, cond a → (a:ℝ) ≤ A) (hcB : ∀ a, cond a → (n.choose a : ℝ) * h a ≤ B) :
    (∑ F : Finset (Fin n), if cond F.card then h F.card else 0) ≤ (A + 1) * B := by
  classical
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
    (fun m => if cond m then h m else 0)]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (if cond m then h m else 0))
      = ∑ m ∈ (Finset.range (n + 1)).filter cond, (n.choose m : ℝ) * h m := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ m ∈ (Finset.range (n + 1)).filter cond, B :=
        Finset.sum_le_sum fun m hm => hcB m (Finset.mem_filter.1 hm).2
    _ = ((Finset.range (n + 1)).filter cond).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A + 1) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        have hsub : (Finset.range (n + 1)).filter cond ⊆ Finset.range (⌊A⌋₊ + 1) := by
          intro m hm
          have := hcA m (Finset.mem_filter.1 hm).2
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor this))
        calc (((Finset.range (n + 1)).filter cond).card : ℝ) ≤ ((⌊A⌋₊ + 1 : ℕ) : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
          _ ≤ A + 1 := by push_cast; linarith [Nat.floor_le hA]
lemma core45 (k : ℕ) (ℓ lb L ε : ℝ) (hℓ : 0 ≤ ℓ) (hε : 0 < ε) (hL : 0 < L)
    (hkL : 4 * ((k:ℝ) + 2) ≤ ε * L)
    (hrel : L ^ (k + 1) * lb = (Nat.factorial k : ℝ) * ℓ) (c₀ : ℕ)
    (hc : (1 + ε / 2) * L ≤ c₀) :
    ℓ / ((k:ℝ) + 1) + ℓ * ε / 4 ≤ lb * (c₀.choose (k + 1) : ℝ) := by
  have hkc : k + 1 ≤ c₀ + 1 := by
    have : ((k:ℝ) + 1) ≤ c₀ := by nlinarith
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((c₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have h1 : ((c₀ + 1 - (k + 1) : ℕ) : ℝ) ^ (k + 1) ≤
      (Nat.factorial (k + 1) : ℝ) * (c₀.choose (k + 1) : ℝ) := by
    have := Nat.pow_sub_le_descFactorial c₀ (k + 1)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have hx : ((c₀ + 1 - (k + 1) : ℕ) : ℝ) = (c₀:ℝ) - k := by
    rw [Nat.cast_sub hkc]; push_cast; ring
  rw [hx] at h1
  have hy : (1 + ε / 4) * L ≤ (c₀:ℝ) - k := by nlinarith
  have hpow : ((1 + ε / 4) * L) ^ (k + 1) ≤ ((c₀:ℝ) - k) ^ (k + 1) :=
    pow_le_pow_left₀ (by positivity) hy _
  have hbern : 1 + ((k + 1 : ℕ) : ℝ) * (ε / 4) ≤ (1 + ε / 4) ^ (k + 1) :=
    one_add_mul_le_pow (by linarith) _
  have hfac : (Nat.factorial (k + 1) : ℝ) = ((k:ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hkf : 0 < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hlb : 0 ≤ lb := by
    by_contra hneg
    push Not at hneg
    have h5 := mul_neg_of_pos_of_neg (pow_pos hL (k + 1)) hneg
    rw [hrel] at h5
    linarith [show 0 ≤ (Nat.factorial k : ℝ) * ℓ by positivity]
  have key : (ℓ / ((k:ℝ) + 1) + ℓ * ε / 4) * (((k:ℝ) + 1) * (Nat.factorial k : ℝ))
      ≤ lb * (c₀.choose (k + 1) : ℝ) * (((k:ℝ) + 1) * (Nat.factorial k : ℝ)) := by
    have lhs : (ℓ / ((k:ℝ) + 1) + ℓ * ε / 4) * (((k:ℝ) + 1) * (Nat.factorial k : ℝ))
        = (Nat.factorial k : ℝ) * ℓ * (1 + ((k + 1 : ℕ) : ℝ) * (ε / 4)) := by
      field_simp; push_cast; ring
    rw [lhs, show lb * (c₀.choose (k + 1) : ℝ) * (((k:ℝ) + 1) * (Nat.factorial k : ℝ)) =
      lb * ((Nat.factorial (k + 1) : ℝ) * (c₀.choose (k + 1) : ℝ)) by rw [hfac]; ring]
    calc (Nat.factorial k : ℝ) * ℓ * (1 + ((k + 1 : ℕ) : ℝ) * (ε / 4))
        ≤ (Nat.factorial k : ℝ) * ℓ * (1 + ε / 4) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hbern (by positivity)
      _ = lb * (L ^ (k + 1) * (1 + ε / 4) ^ (k + 1)) := by rw [← hrel]; ring
      _ = lb * ((1 + ε / 4) * L) ^ (k + 1) := by rw [mul_pow]; ring
      _ ≤ lb * ((c₀:ℝ) - k) ^ (k + 1) := mul_le_mul_of_nonneg_left hpow hlb
      _ ≤ lb * ((Nat.factorial (k + 1) : ℝ) * (c₀.choose (k + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hlb
  exact le_of_mul_le_mul_right key (by positivity)
lemma xterm (n r : ℕ) (hr : 2 ≤ r) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hn : 1 ≤ n)
    (L ε : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (hrel : L ^ (r - 1) * (-Real.log (1 - p)) =
      (Nat.factorial (r - 2) : ℝ) * Real.log ((n:ℝ) ^ (r - 1) * p))
    (hℓ : 0 ≤ Real.log ((n:ℝ) ^ (r - 1) * p))
    (hrL : 4 * (r:ℝ) ≤ ε * L) (hcL : Real.exp 1 ≤ ε * L / 4 * Real.rpow p (1 / ((r:ℝ) - 1)))
    (c₀ : ℕ) (hc : (1 + ε / 2) * L ≤ c₀) (b : ℕ) (hb : ε * L / 4 ≤ b) :
    (n.choose b : ℝ) * ((1 - p) ^ (c₀.choose (r - 1))) ^ b ≤
      Real.exp (-(ε ^ 2 * Real.log ((n:ℝ) ^ (r - 1) * p) * L / 16)) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : k + 2 - 2 = k := by omega
  rw [e1] at hrel hℓ ⊢; rw [e2] at hrel
  set ℓ := Real.log ((n:ℝ) ^ (k + 1) * p) with hℓdef
  set lb := -Real.log (1 - p) with hlbdef
  set c := Real.rpow p (1 / (((k + 2 : ℕ) : ℝ) - 1)) with hcdef
  have hcpos : 0 < c := Real.rpow_pos_of_pos hp0 _
  have hbpos : (0:ℝ) < b := lt_of_lt_of_le (by positivity) hb
  have hb0 : 0 < b := by exact_mod_cast hbpos
  have hcore := core45 k ℓ lb L ε hℓ hε hL (by push_cast at hrL; linarith) hrel c₀ hc
  have hnc : (n:ℝ) * c = Real.exp (ℓ / (((k + 2 : ℕ) : ℝ) - 1)) := by
    have := np_rpow n (k + 2) hr p hp0 hn
    rw [e1] at this; exact this
  have hr1 : (((k + 2 : ℕ) : ℝ) - 1) = (k:ℝ) + 1 := by push_cast; ring
  rw [hr1] at hnc
  have hbase : (n:ℝ) * Real.exp 1 / b ≤ Real.exp (ℓ / ((k:ℝ) + 1)) := by
    rw [← hnc, div_le_iff₀ hbpos]
    have h3 : Real.exp 1 ≤ c * b := by
      have : ε * L / 4 * c ≤ b * c := mul_le_mul_of_nonneg_right hb hcpos.le
      linarith
    nlinarith [show (0:ℝ) ≤ n by positivity]
  have hq : (1 - p) ^ (c₀.choose (k + 1)) = Real.exp (-(lb * (c₀.choose (k + 1) : ℝ))) := by
    rw [hlbdef, show -(-Real.log (1 - p) * (c₀.choose (k + 1) : ℝ)) =
      (c₀.choose (k + 1) : ℝ) * Real.log (1 - p) by ring, Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hch := choose_le_exp n b hb0
  rw [hq, ← Real.exp_nat_mul]
  calc (n.choose b : ℝ) * Real.exp (b * -(lb * (c₀.choose (k + 1) : ℝ)))
      ≤ ((n:ℝ) * Real.exp 1 / b) ^ b * Real.exp (b * -(lb * (c₀.choose (k + 1) : ℝ))) :=
        mul_le_mul_of_nonneg_right hch (Real.exp_pos _).le
    _ ≤ Real.exp (ℓ / ((k:ℝ) + 1)) ^ b * Real.exp (b * -(lb * (c₀.choose (k + 1) : ℝ))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase b) (Real.exp_pos _).le
    _ = Real.exp (b * (ℓ / ((k:ℝ) + 1) - lb * (c₀.choose (k + 1) : ℝ))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (b * (-(ℓ * ε / 4))) := by
        apply Real.exp_le_exp.2
        exact mul_le_mul_of_nonneg_left (by linarith) hbpos.le
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have : ε * L / 4 * (ℓ * ε / 4) ≤ b * (ℓ * ε / 4) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
        nlinarith
lemma yterm (n r : ℕ) (hr : 2 ≤ r) (p : ℝ) (hp0 : 0 < p) (hn : 1 ≤ n) (L : ℝ)
    (hℓ : 0 ≤ Real.log ((n:ℝ) ^ (r - 1) * p))
    (hcL : Real.exp 1 ≤ L * Real.rpow p (1 / ((r:ℝ) - 1))) (a : ℕ) (ha1 : L ≤ a) (ha2 : (a:ℝ) ≤ 3 * L) :
    (n.choose a : ℝ) ≤ Real.exp (3 * Real.log ((n:ℝ) ^ (r - 1) * p) * L) := by
  set ℓ := Real.log ((n:ℝ) ^ (r - 1) * p)
  set c := Real.rpow p (1 / ((r:ℝ) - 1))
  have hcpos : 0 < c := Real.rpow_pos_of_pos hp0 _
  have hLpos : 0 < L := by
    by_contra h; push Not at h
    have : L * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hcpos.le
    linarith [Real.exp_pos 1]
  have hapos : (0:ℝ) < a := lt_of_lt_of_le hLpos ha1
  have ha0 : 0 < a := by exact_mod_cast hapos
  have hnc := np_rpow n r hr p hp0 hn
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (1:ℝ) ≤ (r:ℝ) - 1 := by linarith
  have hbase : (n:ℝ) * Real.exp 1 / a ≤ Real.exp ℓ := by
    calc (n:ℝ) * Real.exp 1 / a ≤ (n:ℝ) * c := by
          rw [div_le_iff₀ hapos]
          have : L * c ≤ a * c := mul_le_mul_of_nonneg_right ha1 hcpos.le
          nlinarith [show (0:ℝ) ≤ n by positivity]
      _ = Real.exp (ℓ / ((r:ℝ) - 1)) := hnc
      _ ≤ Real.exp ℓ := by
          apply Real.exp_le_exp.2
          rw [div_le_iff₀ (by linarith)]; nlinarith
  calc (n.choose a : ℝ) ≤ ((n:ℝ) * Real.exp 1 / a) ^ a := choose_le_exp n a ha0
    _ ≤ Real.exp ℓ ^ a := pow_le_pow_left₀ (by positivity) hbase a
    _ = Real.exp (a * ℓ) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (3 * ℓ * L) := by
        apply Real.exp_le_exp.2; nlinarith
end L45MO
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45MO
open Classical in
lemma sum_split {α : Type*} [Fintype α] [DecidableEq α] (U : Finset α) (Q : Finset α → Prop)
    (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    (∑ s : Finset α, if Q (s \ U) then w (s \ U).card else 0) ≤
      2 ^ U.card * ∑ F : Finset α, if Q F then w F.card else 0 := by
  let ψ : Finset α → Finset α × Finset α := fun s => (s \ U, s ∩ U)
  let φ : Finset α × Finset α → ℝ := fun x => if Q x.1 then w x.1.card else 0
  have hφ : ∀ x, 0 ≤ φ x := fun x => by simp only [φ]; split_ifs; exacts [hw _, le_rfl]
  have hinj : Set.InjOn ψ (Finset.univ : Finset (Finset α)) := by
    intro s _ s' _ h
    simp only [ψ, Prod.mk.injEq] at h
    rw [← Finset.sdiff_union_inter s U, ← Finset.sdiff_union_inter s' U, h.1, h.2]
  calc (∑ s : Finset α, if Q (s \ U) then w (s \ U).card else 0)
      = ∑ s : Finset α, φ (ψ s) := rfl
    _ = ∑ x ∈ Finset.univ.image ψ, φ x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ (Finset.univ : Finset (Finset α)) ×ˢ U.powerset, φ x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
          simp [ψ, Finset.inter_subset_right]
        · intro x _ _; exact hφ x
    _ = ∑ F : Finset α, ∑ O ∈ U.powerset, φ (F, O) := Finset.sum_product _ _ _
    _ = ∑ F : Finset α, 2 ^ U.card * (if Q F then w F.card else 0) := by
        refine Finset.sum_congr rfl fun F _ => ?_
        simp only [φ, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring
    _ = _ := by rw [Finset.mul_sum]
lemma final45 (T K M : ℕ) (L ℓ ε : ℝ) (hT : 2 ≤ T) (hK : 1 ≤ K)
    (hKε : 192 ≤ (K:ℝ) * ε ^ 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L)
    (hℓ : ((K:ℝ) + 1) ^ 2 ≤ ℓ) (hM : (M:ℝ) ≤ 3 * ((K:ℝ) + 1) * L) :
    ((T:ℝ) + 1) ^ (K + 1) * ((3 * L + 1) * Real.exp (3 * ℓ * L)) *
      (Real.exp M * ((ε * L / 2 + 1) * Real.exp (-(ε ^ 2 * ℓ * L / 16)))) ^ K ≤
      (T:ℝ) ^ (4 * K) * Real.exp (-ℓ * L) := by
  have hTr : (2:ℝ) ≤ T := by exact_mod_cast hT
  have hT1 : ((T:ℝ) + 1) ^ (K + 1) ≤ (T:ℝ) ^ (4 * K) := by
    calc ((T:ℝ) + 1) ^ (K + 1) ≤ ((T:ℝ) ^ 2) ^ (K + 1) :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) _
      _ = (T:ℝ) ^ (2 * K + 2) := by rw [← pow_mul]; ring_nf
      _ ≤ (T:ℝ) ^ (4 * K) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : 3 * L + 1 ≤ Real.exp (3 * L) := by linarith [Real.add_one_le_exp (3 * L)]
  have h4 : ε * L / 2 + 1 ≤ Real.exp L := by
    have := Real.add_one_le_exp L; nlinarith
  have hℓ0 : 0 ≤ ℓ := le_trans (by positivity) hℓ
  have hrest : ((3 * L + 1) * Real.exp (3 * ℓ * L)) *
      (Real.exp M * ((ε * L / 2 + 1) * Real.exp (-(ε ^ 2 * ℓ * L / 16)))) ^ K ≤
      Real.exp (-ℓ * L) := by
    calc ((3 * L + 1) * Real.exp (3 * ℓ * L)) *
          (Real.exp M * ((ε * L / 2 + 1) * Real.exp (-(ε ^ 2 * ℓ * L / 16)))) ^ K
        ≤ (Real.exp (3 * L) * Real.exp (3 * ℓ * L)) *
          (Real.exp M * (Real.exp L * Real.exp (-(ε ^ 2 * ℓ * L / 16)))) ^ K := by
          gcongr
      _ = Real.exp (3 * L + 3 * ℓ * L + K * (M + L - ε ^ 2 * ℓ * L / 16)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (-ℓ * L) := by
          apply Real.exp_le_exp.2
          have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
          have hA : (K:ℝ) * (ε ^ 2 * ℓ * L / 16) ≥ 12 * (ℓ * L) := by
            have : (K:ℝ) * ε ^ 2 * (ℓ * L) ≥ 192 * (ℓ * L) :=
              mul_le_mul_of_nonneg_right hKε (by positivity)
            nlinarith
          have hB : (K:ℝ) * M ≤ 3 * (K:ℝ) * ((K:ℝ) + 1) * L := by nlinarith
          have hC : (3 + 3 * (K:ℝ) * ((K:ℝ) + 1) + K) * L ≤ 8 * ℓ * L := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            nlinarith
          nlinarith
  calc ((T:ℝ) + 1) ^ (K + 1) * ((3 * L + 1) * Real.exp (3 * ℓ * L)) *
        (Real.exp M * ((ε * L / 2 + 1) * Real.exp (-(ε ^ 2 * ℓ * L / 16)))) ^ K
      = ((T:ℝ) + 1) ^ (K + 1) * (((3 * L + 1) * Real.exp (3 * ℓ * L)) *
        (Real.exp M * ((ε * L / 2 + 1) * Real.exp (-(ε ^ 2 * ℓ * L / 16)))) ^ K) := by ring
    _ ≤ (T:ℝ) ^ (4 * K) * Real.exp (-ℓ * L) := by
        apply mul_le_mul hT1 hrest (by positivity) (by positivity)
end L45MO
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45MO
open Classical in
lemma prob_tuple (n r : ℕ) (hr : 2 ≤ r) (p τ : unitInterval) (hp1 : (p:ℝ) < 1) (K : ℕ)
    (S : Fin (K + 1) → Finset (Fin n)) (t : Fin (K + 1) → ℕ) (c₀ : ℕ)
    (hc : ∀ i : Fin (K + 1), 0 < i.val → c₀ ≤ (S i ∩ Uu S i).card) :
    pathLaw n r p τ {y | ∀ i : Fin (K + 1), 0 < i.val →
        ∀ e ∈ Efresh (r := r) (S i) (Uu S i), pathGraph y (t i) e = false} ≤
      ENNReal.ofReal (wt (fun U s => ((1 - (p:ℝ)) ^ (c₀.choose (r - 1))) ^ (s \ U).card) S) := by
  let I : Finset (Fin (K + 1)) := Finset.univ.filter (fun i => 0 < i.val)
  let Eall : Finset (Edge n r) := I.biUnion (fun i => Efresh (r := r) (S i) (Uu S i))
  let time : Edge n r → ℕ := fun e =>
    if h : ∃ i : Fin (K + 1), 0 < i.val ∧ e ∈ Efresh (r := r) (S i) (Uu S i)
    then t (Classical.choose h) else 0
  have hsub : {y | ∀ i : Fin (K + 1), 0 < i.val →
        ∀ e ∈ Efresh (r := r) (S i) (Uu S i), pathGraph y (t i) e = false} ⊆
      {y | ∀ e ∈ Eall, pathGraph y (time e) e = false} := by
    intro y hy e he
    have hex : ∃ i : Fin (K + 1), 0 < i.val ∧ e ∈ Efresh (r := r) (S i) (Uu S i) := by
      obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 he
      exact ⟨i, (Finset.mem_filter.1 hi).2, he⟩
    simp only [time, dif_pos hex]
    exact hy _ (Classical.choose_spec hex).1 e (Classical.choose_spec hex).2
  have hdisj : (I : Set (Fin (K + 1))).PairwiseDisjoint (fun i => Efresh (r := r) (S i) (Uu S i)) := by
    intro i _ j _ hij
    have hsubU : ∀ a b : Fin (K + 1), a < b → S a ⊆ Uu S b := by
      intro a b hab x hx
      exact Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩, hx⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact Efresh_disj _ _ _ _ (hsubU i j h)
    · exact (Efresh_disj _ _ _ _ (hsubU j i h)).symm
  have hcard : Eall.card = ∑ i ∈ I, (Efresh (r := r) (S i) (Uu S i)).card := Finset.card_biUnion hdisj
  have hp0' : 0 ≤ 1 - (p:ℝ) := by linarith [p.2.2]
  have hp1' : 1 - (p:ℝ) ≤ 1 := by linarith [p.2.1]
  calc pathLaw n r p τ _ ≤ pathLaw n r p τ {y | ∀ e ∈ Eall, pathGraph y (time e) e = false} :=
        measure_mono hsub
    _ = ENNReal.ofReal (1 - (p:ℝ)) ^ Eall.card := pathLaw_edges_absent p τ Eall time
    _ = ENNReal.ofReal ((1 - (p:ℝ)) ^ Eall.card) := (ENNReal.ofReal_pow hp0' _).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [hcard, ← Finset.prod_pow_eq_pow_sum]
        unfold wt
        rw [← Finset.prod_filter]
        refine Finset.prod_le_prod (fun i _ => by positivity) (fun i hi => ?_)
        have hi' := (Finset.mem_filter.1 hi).2
        show _ ≤ ((1 - (p:ℝ)) ^ (c₀.choose (r - 1))) ^ (S i \ Uu S i).card
        rw [← pow_mul]
        apply pow_le_pow_of_le_one hp0' hp1'
        calc c₀.choose (r - 1) * (S i \ Uu S i).card
            ≤ (S i ∩ Uu S i).card.choose (r - 1) * (S i \ Uu S i).card :=
              Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (hc i hi'))
          _ = (S i \ Uu S i).card * (S i ∩ Uu S i).card.choose (r - 1) := by ring
          _ ≤ _ := card_Efresh (by omega) _ _
end L45MO
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
open RandomIsetThreshold.Degree RandomIsetThreshold.Degree.L45MO
universe u_lemma_4_5_O
theorem solution
(r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    ∃ d₀ : ℝ, Real.exp 1 ≤ d₀ ∧
      ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 / 2 ∧ ∃ n₁ : ℕ, 4 ≤ n₁ ∧
      ∀ (d ξ : ℝ), d₀ ≤ d → 0 < ξ → ξ ≤ ξ₀ →
      ∀ n : ℕ, n₁ ≤ n → ∀ p : unitInterval, Regime n r p d ξ →
      ∀ κ : ℝ, 0 < κ ∧ κ < 1 / Real.exp 1 → noiseRate n r p κ ≤ 1 / 2 →
      ∀ (Ω : Type u_lemma_4_5_O) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (f : Cube n r → Ω → Vector n), SeedMeasurable f →
      let T := horizon n r p ε κ
      let K := blockCount ε
      let L := scale n r p
      let ell := Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ))
      sectionProbability (n := n) (r := r) p κ μ ((eventO p ε κ)ᶜ ∩ eventM p ε κ) ≤
        (T : ℝ) ^ (4 * K) * Real.exp (-ell * L) := by
  classical
  obtain ⟨d₀, hd₀, ξ₀, hξ₀, n₀, hn₀, H⟩ := claim_4_7 r hr ε hε.1
  refine ⟨max d₀ (Real.exp (((blockCount ε : ℝ) + 1) ^ 2)), le_trans hd₀ (le_max_left _ _),
    min ξ₀ (1/2), lt_min hξ₀ (by norm_num), min_le_right _ _, max n₀ 4, le_max_right _ _, ?_⟩
  intro d ξ hd hξ hξ' n hn p hreg κ hκ hτ Ω _ μ _ f hf T K L ell
  have hL47 := H d ξ (le_trans (le_max_left _ _) hd) hξ (le_trans hξ' (min_le_left _ _)) n
    (le_trans (le_max_left _ _) hn) p hreg
  have hn1 : 1 ≤ n := le_trans (by norm_num) (le_trans (le_max_right n₀ 4) hn)
  have hdd : Real.exp 1 ≤ d := le_trans hd₀ (le_trans (le_max_left _ _) hd)
  obtain ⟨hp0, hp1, hℓe⟩ := regime_basic n r hr p d ξ hdd hn1 hreg
  set c := Real.rpow (p:ℝ) (1 / ((r:ℝ) - 1)) with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos hp0 _
  have hc1 : c ≤ 1 := by
    have hr1 : (0:ℝ) ≤ 1 / ((r:ℝ) - 1) := by
      have : (2:ℝ) ≤ r := by exact_mod_cast hr
      exact div_nonneg zero_le_one (by linarith)
    exact Real.rpow_le_one hp0.le p.2.2 hr1
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hLL : 4 * Real.exp 1 * (r:ℝ) / c ≤ scale n r p := le_trans hL47 (min_le_left _ _)
  have hεL : 4 * Real.exp 1 * (r:ℝ) / c ≤ ε * scale n r p := le_trans hL47 (min_le_right _ _)
  have hE : (2.7:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hge : 4 * Real.exp 1 * (r:ℝ) ≤ 4 * Real.exp 1 * (r:ℝ) / c := by
    rw [le_div_iff₀ hcpos]
    have := mul_le_mul_of_nonneg_left hc1 (by positivity : (0:ℝ) ≤ 4 * Real.exp 1 * r); linarith
  have hL1 : 10 * (r:ℝ) ≤ scale n r p := by nlinarith
  have hrL : 4 * (r:ℝ) ≤ ε * scale n r p := by nlinarith
  have hL2 : Real.exp 1 ≤ scale n r p * c := by
    have := (div_le_iff₀ hcpos).1 hLL
    have : Real.exp 1 ≤ 4 * Real.exp 1 * r := by nlinarith [Real.exp_pos 1]
    linarith
  have hcL : Real.exp 1 ≤ ε * scale n r p / 4 * c := by
    have := (div_le_iff₀ hcpos).1 hεL
    have : Real.exp 1 ≤ Real.exp 1 * r := by nlinarith [Real.exp_pos 1]
    nlinarith
  have hLpos : 0 < scale n r p := by nlinarith
  have hrel := scale_rel n r hr p hp0 hp1 (le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) hℓe)
  obtain ⟨-, hK192, hT2⟩ := horizon_facts n r p ε κ hε hκ hp0 hp1 hLpos
  have hℓK : ((K:ℝ) + 1) ^ 2 ≤ ell := by
    show ((blockCount ε : ℝ) + 1) ^ 2 ≤ Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ))
    have hnp : d ≤ (n:ℝ) ^ (r - 1) * p := by
      have h1 := hreg.1
      have hn' : (0:ℝ) < (n:ℝ) ^ (r - 1) := pow_pos (by exact_mod_cast hn1) _
      rw [div_le_iff₀ hn'] at h1; linarith
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
    exact le_trans (le_max_right _ _) (le_trans hd hnp)
  have hℓ0 : 0 ≤ ell := le_trans (by positivity) hℓK
  have hKε : (192:ℝ) ≤ (K:ℝ) * ε ^ 2 := by
    show (192:ℝ) ≤ (blockCount ε : ℝ) * ε ^ 2
    unfold blockCount
    have := Nat.le_ceil (192 / ε ^ 2)
    have hε2 : 0 < ε ^ 2 := pow_pos hε.1 2
    calc (192:ℝ) = 192 / ε ^ 2 * ε ^ 2 := by rw [div_mul_cancel₀ _ hε2.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right this hε2.le
  set Lr := scale n r p with hLr
  let M : ℕ := ⌊3 * ((K:ℝ) + 1) * Lr⌋₊
  let c₀ : ℕ := ⌈(1 + ε / 2) * Lr⌉₊
  let q : ℝ := (1 - (p:ℝ)) ^ (c₀.choose (r - 1))
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) _
  let P0 : Finset (Fin n) → Prop := fun s => (1 + ε) * Lr ≤ s.card ∧ (s.card : ℝ) < 3 * Lr
  let P : Finset (Fin n) → Finset (Fin n) → Prop := fun U s =>
    U.card ≤ M ∧ (1 + ε) * Lr ≤ s.card ∧ ε * Lr / 4 ≤ (s \ U).card ∧ ((s \ U).card : ℝ) ≤ ε * Lr / 2
  let g : Finset (Fin n) → Finset (Fin n) → ℝ := fun U s => q ^ (s \ U).card
  have hg : ∀ U s, 0 ≤ g U s := fun U s => pow_nonneg hq0 _
  let Y : ℝ := (3 * Lr + 1) * Real.exp (3 * ell * Lr)
  let X : ℝ := Real.exp M * ((ε * Lr / 2 + 1) * Real.exp (-(ε ^ 2 * ell * Lr / 16)))
  have hεLp : 0 < ε * Lr := mul_pos hε.1 hLpos
  have hX0 : 0 ≤ X := mul_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith) (Real.exp_pos _).le)
  have hY : (∑ s : Finset (Fin n), if P0 s then (1:ℝ) else 0) ≤ Y := by
    have := sum_card_window n (fun a => (1 + ε) * Lr ≤ a ∧ (a:ℝ) < 3 * Lr) (fun _ => 1)
      (3 * Lr) (Real.exp (3 * ell * Lr)) (by linarith) (Real.exp_pos _).le
      (fun a ha => ha.2.le) (fun a ha => by
        rw [mul_one]
        exact yterm n r hr p hp0 hn1 Lr hℓ0 hL2 a (by nlinarith [ha.1]) ha.2.le)
    convert this
  have hX : ∀ U, (∑ s : Finset (Fin n), if P U s then g U s else 0) ≤ X := by
    intro U
    by_cases hU : U.card ≤ M
    · calc (∑ s : Finset (Fin n), if P U s then g U s else 0)
          ≤ ∑ s : Finset (Fin n), if (ε * Lr / 4 ≤ (s \ U).card ∧ ((s \ U).card : ℝ) ≤ ε * Lr / 2)
              then q ^ (s \ U).card else 0 := by
            refine Finset.sum_le_sum fun s _ => ?_
            by_cases h : P U s
            · rw [if_pos h, if_pos ⟨h.2.2.1, h.2.2.2⟩]
            · rw [if_neg h]; split_ifs; exacts [pow_nonneg hq0 _, le_rfl]
        _ ≤ 2 ^ U.card * ∑ F : Finset (Fin n), if (ε * Lr / 4 ≤ F.card ∧ (F.card : ℝ) ≤ ε * Lr / 2)
              then q ^ F.card else 0 := by
            convert sum_split U (fun F => ε * Lr / 4 ≤ F.card ∧ (F.card : ℝ) ≤ ε * Lr / 2) (fun m => q ^ m)
              (fun m => pow_nonneg hq0 m)
        _ ≤ Real.exp M * ((ε * Lr / 2 + 1) * Real.exp (-(ε ^ 2 * ell * Lr / 16))) := by
            apply mul_le_mul
            · calc (2:ℝ) ^ U.card ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hU
                _ ≤ Real.exp 1 ^ M := pow_le_pow_left₀ (by norm_num) (by linarith) _
                _ = Real.exp M := by rw [← Real.exp_nat_mul, mul_one]
            · refine le_trans (le_of_eq ?_) (sum_card_window n (fun b => ε * Lr / 4 ≤ b ∧ (b:ℝ) ≤ ε * Lr / 2) (fun m => q ^ m)
                (ε * Lr / 2) _ (by linarith) (Real.exp_pos _).le (fun a ha => ha.2) (fun b hb =>
                  xterm n r hr p hp0 hp1 hn1 Lr ε hε.1 hLpos hrel hℓ0 hrL hcL c₀ (Nat.le_ceil _) b hb.1))
              exact Finset.sum_congr rfl fun F _ => by congr
            · exact Finset.sum_nonneg fun F _ => by split_ifs; exacts [pow_nonneg hq0 _, le_rfl]
            · exact (Real.exp_pos _).le
    · refine le_trans (le_of_eq ?_) hX0
      exact Finset.sum_eq_zero fun s _ => if_neg (fun h => hU h.1)
  have hcount := count_le P0 P g hg Y X hX0 (by convert hY) (fun U => by convert hX U) K
  have hL1' : (1:ℝ) ≤ Lr := by linarith
  have hMle : (M:ℝ) ≤ 3 * ((K:ℝ) + 1) * Lr := Nat.floor_le (by positivity)
  have hK1 : 1 ≤ K := le_trans (by norm_num) hK192
  have hfin : ((T:ℝ) + 1) ^ (K + 1) * Y * X ^ K ≤ (T:ℝ) ^ (4 * K) * Real.exp (-ell * Lr) :=
    final45 T K M Lr ell ε hT2 hK1 hKε hε.1 hε.2 hL1' hℓK hMle
  let A : (Fin (K + 1) → Fin (T + 1)) → (Fin (K + 1) → Finset (Fin n)) → Set (PathSample n r) :=
    fun t S => {y | ∀ i : Fin (K + 1), 0 < i.val →
        ∀ e ∈ Efresh (r := r) (S i) (Uu S i), pathGraph y (t i) e = false}
  let V : Finset (Fin (K + 1) → Finset (Fin n)) := Finset.univ.filter (Valid P0 P)
  have hsumV : ∑ S ∈ V, wt g S ≤ Y * X ^ K := by
    rw [Finset.sum_filter]; convert hcount
  let B : Set (PathSample n r) := ⋃ t ∈ (Finset.univ : Finset (Fin (K + 1) → Fin (T + 1))), ⋃ S ∈ V, A t S
  apply section_le_of_subset p κ μ _ B
  · rintro z ⟨hO, hM⟩
    simp only [eventO, Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hO
    simp only [eventM, Set.mem_setOf_eq] at hM
    obtain ⟨S, t, -, htT, hSI, hfresh⟩ := hO
    have hsz : ∀ i, ((S i).card : ℝ) < 3 * Lr := fun i => hM (t i) (htT i) (S i) (hSI i).1
    have hval : Valid P0 P S := by
      refine ⟨⟨(hSI 0).2, hsz 0⟩, fun i hi => ⟨?_, (hSI i).2, (hfresh i hi).1, (hfresh i hi).2⟩⟩
      apply Nat.le_floor
      calc ((Uu S i).card : ℝ) ≤ ∑ j ∈ Finset.univ.filter (fun j => j < i), ((S j).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j => j < i), 3 * Lr :=
            Finset.sum_le_sum fun j _ => (hsz j).le
        _ = (Finset.univ.filter (fun j => j < i)).card * (3 * Lr) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((K:ℝ) + 1) * (3 * Lr) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have := Finset.card_le_univ (Finset.univ.filter (fun j : Fin (K + 1) => j < i))
            simp only [Fintype.card_fin] at this
            exact_mod_cast this
        _ = 3 * ((K:ℝ) + 1) * Lr := by ring
    simp only [B, Set.mem_iUnion]
    refine ⟨fun i => ⟨t i, Nat.lt_succ_of_le (htT i)⟩, Finset.mem_univ _, S,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hval⟩, ?_⟩
    intro i _ e he
    simp only [Efresh, Finset.mem_filter] at he
    by_contra hne
    exact (hSI i).1 e (by simpa using hne) he.2.1
  · positivity
  · show pathLaw n r p (rateParameter n r p κ) B ≤ _
    have hc₀ : ∀ S, Valid P0 P S → ∀ i : Fin (K + 1), 0 < i.val → c₀ ≤ (S i ∩ Uu S i).card := by
      intro S hS i hi
      obtain ⟨-, h1, -, h2⟩ := hS.2 i hi
      apply Nat.ceil_le.2
      have := Finset.card_sdiff_add_card_inter (S i) (Uu S i)
      have h3 : ((S i \ Uu S i).card : ℝ) + ((S i ∩ Uu S i).card : ℝ) = (S i).card := by
        exact_mod_cast this
      linarith
    calc pathLaw n r p (rateParameter n r p κ) B
        ≤ ∑ t ∈ (Finset.univ : Finset (Fin (K + 1) → Fin (T + 1))), ∑ S ∈ V,
            pathLaw n r p (rateParameter n r p κ) (A t S) := by
          refine le_trans (measure_biUnion_finset_le _ _) (Finset.sum_le_sum fun t _ => ?_)
          exact measure_biUnion_finset_le _ _
      _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin (K + 1) → Fin (T + 1))), ∑ S ∈ V,
            ENNReal.ofReal (wt g S) := by
          refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun S hS => ?_
          exact prob_tuple n r hr p _ hp1 K S (fun i => t i) c₀
            (hc₀ S (Finset.mem_filter.1 hS).2)
      _ = ENNReal.ofReal (((T:ℝ) + 1) ^ (K + 1) * ∑ S ∈ V, wt g S) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            ← ENNReal.ofReal_sum_of_nonneg (fun S _ => wt_nonneg g hg S), nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← ENNReal.ofReal_natCast]; push_cast; rfl
      _ ≤ ENNReal.ofReal ((T : ℝ) ^ (4 * K) * Real.exp (-ell * L)) := by
          apply ENNReal.ofReal_le_ofReal
          calc ((T:ℝ) + 1) ^ (K + 1) * ∑ S ∈ V, wt g S ≤ ((T:ℝ) + 1) ^ (K + 1) * (Y * X ^ K) :=
                mul_le_mul_of_nonneg_left hsumV (by positivity)
            _ = ((T:ℝ) + 1) ^ (K + 1) * Y * X ^ K := by ring
            _ ≤ _ := hfin
