-- Prove2me | solution 1 for Mata2024.Bridges.canonicalRawVariation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:31.366857+00:00
-- url     : https://prove2.me/submissions/223939eb-9ac5-4186-b464-1f192c52c1c5

import Theorems.hex_38.hex_88.Thm_Mata2024_Bridges_rawPathEvaluation
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution :
    ∃ V : ℝ≥0×(ℝ≥0 → ℝ) → ℝ≥0∞, Measurable V ∧
      ∀ (T : ℝ≥0) (Y : ℝ≥0 → ℝ), (∀ s, ContinuousWithinAt Y (Ici s) s) →
        V (T,Y) = eVariationOn Y (Icc 0 T) := by
  obtain ⟨E,hmE,hE⟩ := Mata2024.Bridges.rawPathEvaluation
  let Z := ℝ≥0×(ℝ≥0→ℝ)
  let c (k : ℕ) (s : ℝ≥0) := Nat.ceil ((s:ℝ)*(2:ℝ)^k)
  let U (k i : ℕ) (p : Z) := min p.1 ((i:ℝ≥0)/(2:ℝ≥0)^k)
  let V (p : Z) : ℝ≥0∞ := ⨆ k : ℕ, ∑ i ∈ Finset.range (c k p.1),
    edist (E (U k i p,p.2)) (E (U k (i+1) p,p.2))
  have hmV : Measurable V := by
    refine Measurable.iSup fun k => ?_
    let F (z : ℕ×Z) := ∑ i ∈ Finset.range z.1,edist (E (U k i z.2,z.2.2)) (E (U k (i+1) z.2,z.2.2))
    have hmU (i : ℕ) : Measurable (U k i) := measurable_fst.min measurable_const
    have H (i : ℕ) : Measurable (fun p : Z => E (U k i p,p.2)) :=
      hmE.comp ((hmU i).prodMk measurable_snd)
    have hmF : Measurable F := measurable_from_prod_countable_right (fun m =>
      Finset.measurable_sum (Finset.range m) fun i _ => (H i).edist (H (i+1)))
    have hmC : Measurable (c k) := Nat.measurable_ceil.comp (measurable_coe_nnreal_real.mul_const _)
    have hPair : Measurable (fun p : Z => (c k p.1,p)) := (hmC.comp measurable_fst).prodMk measurable_id
    change Measurable (fun p : Z => F (c k p.1,p))
    exact hmF.comp hPair
  refine ⟨V,hmV,?_⟩
  intro T Y hY
  let C (k : ℕ) (s : ℝ≥0) := Nat.ceil ((s : ℝ) * (2 : ℝ)^k)
  let u (k i : ℕ) : ℝ≥0 := min T ((i : ℝ≥0)/(2 : ℝ≥0)^k)
  let Q (k : ℕ) (s : ℝ≥0) := u k (C k s)
  have hp (k : ℕ) : 0 < (2 : ℝ≥0)^k := by positivity
  have hp' (k : ℕ) : 0 < (2 : ℝ)^k := by positivity
  have hC (k : ℕ) : Monotone (C k) := by
    intro a b hab
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (hp' k).le)
  have hu (k : ℕ) : Monotone (u k) := by
    intro a b hab
    exact min_le_min_left T (div_le_div_of_nonneg_right (by exact_mod_cast hab) (hp k).le)
  have hmap (k : ℕ) : MapsTo (Q k) (Icc 0 T) (Icc 0 T) :=
    fun s _ => ⟨bot_le,min_le_left _ _⟩
  have hR (k : ℕ) (s : ℝ≥0) :
      s ≤ (C k s : ℝ≥0)/(2 : ℝ≥0)^k := by
    rw [le_div_iff₀ (hp k)]
    unfold C
    exact_mod_cast Nat.le_ceil ((s : ℝ) * (2 : ℝ)^k)
  have hQT (k : ℕ) : Q k T = T := min_eq_left (hR k T)
  have himg (k : ℕ) : Q k '' Icc 0 T = u k '' Iic (C k T) := by
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨C k s,hC k hs.2,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rcases lt_or_eq_of_le (show j ≤ C k T from hj) with hj' | rfl
      · have hJ : (j : ℝ) < (T : ℝ)*(2 : ℝ)^k := (Nat.lt_ceil).mp hj'
        have ht : (j : ℝ≥0)/(2 : ℝ≥0)^k ≤ T := by
          rw [div_le_iff₀ (hp k)]
          exact_mod_cast hJ.le
        let s : ℝ≥0 := (j : ℝ≥0)/(2 : ℝ≥0)^k
        have hcs : C k s = j := by
          unfold C s
          push_cast
          rw [div_mul_cancel₀ _ (hp' k).ne',Nat.ceil_natCast]
        exact ⟨s,⟨bot_le,ht⟩,by simp [Q,hcs]⟩
      · exact ⟨T,⟨bot_le,le_rfl⟩,rfl⟩
  have hlim (Y : ℝ≥0 → ℝ) (hY : ∀ s, ContinuousWithinAt Y (Ici s) s) (s : ℝ≥0) (hs : s ∈ Icc 0 T) :
      Tendsto (fun k => Y (Q k s)) atTop (𝓝 (Y s)) := by
    have hc := AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto s
    have hq : Tendsto (fun k => Q k s) atTop (𝓝[Ici s] s) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hconst : Tendsto (fun _ : ℕ => T) atTop (𝓝 T) := tendsto_const_nhds
        simpa only [Q,u,C,min_eq_right hs.2] using hconst.min hc
      · exact Eventually.of_forall (fun k => le_min hs.2 (hR k s))
    exact (hY s).tendsto.comp hq
  let G (k : ℕ) := ∑ i ∈ Finset.range (C k T), edist (Y (u k i)) (Y (u k (i+1)))
  have hQ (k : ℕ) : Monotone (Q k) := (hu k).comp (hC k)
  have he (k : ℕ) : eVariationOn (Y ∘ Q k) (Icc 0 T) = G k := by
    rw [eVariationOn.comp_eq_of_monotoneOn _ _ ((hQ k).monotoneOn (Icc 0 T)),himg,
      eVariationOn.image_range_of_monotone _ (hu k)]
  have eq : V (T,Y) = ⨆ k, G k := by
    dsimp [V,G,U,c,C,u]
    simp_rw [hE Y hY]
  rw [eq]
  change (⨆ k, G k) = eVariationOn Y (Icc 0 T)
  apply le_antisymm
  · apply iSup_le
    intro k
    rw [← he k]
    exact eVariationOn.comp_le_of_monotoneOn _ _ ((hQ k).monotoneOn (Icc 0 T)) (hmap k)
  · by_contra! h
    have hh := eVariationOn.lowerSemicontinuous_aux (F := fun k s => Y (Q k s))
      (p := atTop) (fun s hs => hlim Y hY s hs) h
    obtain ⟨k,hk⟩ := hh.exists
    exact hk.not_ge (he k ▸ le_iSup G k)
