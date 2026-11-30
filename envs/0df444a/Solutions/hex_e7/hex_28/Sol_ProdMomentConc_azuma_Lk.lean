-- Prove2me | solution 1 for ProdMomentConc.azuma_Lk
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T09:57:59.011639+00:00
-- url     : https://prove2.me/submissions/574fcdb5-72bc-4d43-8d39-b02c975135ae

import Mathlib
import Definitions.hex_81.hex_ce.Def_ProdMomentConc_kSubsetLaw
import Definitions.hex_8a.hex_db.Def_ProdMomentConc_Lk


open MeasureTheory ProbabilityTheory

section -- Azuma


open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace ProdMomentConc.Azuma

variable {α : Type*} [DecidableEq α]

/-- The test function changes by at most `d` on replacing a single element. -/
def ExchangeBound (f : Finset α → ℝ) (d : ℝ) : Prop :=
  ∀ S a b, |f (insert a S) - f (insert b S)| ≤ d

lemma Lk_exchange_bound {m n : ℕ} (P : Fin n → Finset (Fin m)) (d : ℕ)
    (hd : ∀ i, (P i).card ≤ d) : ExchangeBound (fun S ↦ (Lk P S : ℝ)) (d : ℝ) := by
  classical
  intro S a b
  let V := S.biUnion P
  have lower (i : Fin n) : (V.card : ℝ) ≤ ((P i ∪ V).card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.subset_union_right
  have ub (i : Fin n) : ((P i ∪ V).card : ℝ) ≤ (V.card : ℝ) + d := by
    have hi := hd i
    have hc := Finset.card_union_le (P i) V
    exact_mod_cast (show (P i ∪ V).card ≤ V.card + d by omega)
  change |(Lk P (insert a S) : ℝ) - (Lk P (insert b S) : ℝ)| ≤ d
  simp only [Lk, Finset.biUnion_insert, ← show V = S.biUnion P from rfl]
  rw [abs_le]
  constructor <;> linarith [lower a, lower b, ub a, ub b]

lemma ExchangeBound.preinsert {f : Finset α → ℝ} {d : ℝ} (h : ExchangeBound f d)
    (a : α) : ExchangeBound (fun S ↦ f (insert a S)) d := by
  intro S b c
  simpa only [Finset.insert_comm a b, Finset.insert_comm a c] using h (insert a S) b c

lemma swap_map_erase (U : Finset α) {a b : α} (ha : a ∈ U) (hb : b ∈ U) :
    (U.erase a).map (Equiv.swap a b).toEmbedding = U.erase b := by
  have hU : U.map (Equiv.swap a b).toEmbedding = U := by
    ext x
    rw [Finset.mem_map_equiv, Equiv.symm_swap]
    by_cases hxa : x = a
    · subst x
      simp [ha, hb]
    by_cases hxb : x = b
    · subst x
      simp [ha, hb]
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  rw [Finset.map_erase, hU]
  simp

lemma swap_completions {f : Finset α → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hf : ExchangeBound f d) {a b : α} {A : Finset α} (ha : a ∉ A) :
    |f (insert a A) - f (insert b (A.map (Equiv.swap a b).toEmbedding))| ≤ d := by
  by_cases hab : a = b
  · subst b
    simpa using hd
  have hfix (C : Finset α) (hac : a ∉ C) (hbc : b ∉ C) :
      C.map (Equiv.swap a b).toEmbedding = C := by
    ext x
    rw [Finset.mem_map_equiv, Equiv.symm_swap]
    by_cases hxa : x = a
    · subst x
      simp [hac, hbc]
    by_cases hxb : x = b
    · subst x
      simp [hac, hbc]
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  by_cases hb : b ∈ A
  · have he : A.map (Equiv.swap a b).toEmbedding = insert a (A.erase b) := by
      rw [← Finset.insert_erase hb, Finset.map_insert,
        hfix (A.erase b) (fun h ↦ ha (Finset.mem_of_mem_erase h)) (Finset.notMem_erase _ _)]
      simp
    rw [he, Finset.insert_comm b a, Finset.insert_erase hb, sub_self, abs_zero]
    exact hd
  · rw [hfix A ha hb]
    exact hf A a b

noncomputable def sampleMean (U : Finset α) (j : ℕ) (f : Finset α → ℝ) : ℝ :=
  𝔼 A ∈ U.powersetCard j, f A

lemma child_means_exchange (U : Finset α) (j : ℕ) (f : Finset α → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (hf : ExchangeBound f d) (a b : α) (ha : a ∈ U) (hb : b ∈ U)
    (hj : j < U.card) :
    |sampleMean (U.erase a) j (fun A ↦ f (insert a A)) -
      sampleMean (U.erase b) j (fun A ↦ f (insert b A))| ≤ d := by
  classical
  let C := (U.erase a).powersetCard j
  have hC : C.Nonempty := by
    apply Finset.powersetCard_nonempty.mpr
    rw [Finset.card_erase_of_mem ha]
    omega
  have hmap : (U.erase b).powersetCard j =
      C.map (Finset.mapEmbedding (Equiv.swap a b).toEmbedding).toEmbedding := by
    rw [← swap_map_erase U ha hb, Finset.powersetCard_map]
  have hmeanmap : sampleMean (U.erase b) j (fun A ↦ f (insert b A)) =
      𝔼 A ∈ C, f (insert b (A.map (Equiv.swap a b).toEmbedding)) := by
    unfold sampleMean
    rw [hmap]
    simp only [Finset.expect, Finset.card_map, Finset.sum_map]
    rfl
  rw [hmeanmap]
  change |(𝔼 A ∈ C, f (insert a A)) -
    (𝔼 A ∈ C, f (insert b (A.map (Equiv.swap a b).toEmbedding)))| ≤ d
  rw [← Finset.expect_sub_distrib]
  apply (Finset.abs_expect_le C _).trans
  apply Finset.expect_le hC
  intro A hA
  have hsub : A ⊆ U.erase a := (Finset.mem_powersetCard.mp hA).1
  exact swap_completions hd hf (fun h ↦ Finset.notMem_erase a U (hsub h))

#print axioms Lk_exchange_bound
#print axioms child_means_exchange

/-- Counting a set with a distinguished first element counts every set exactly `j+1` times. -/
lemma sum_distinguished (U : Finset α) (j : ℕ) (f : Finset α → ℝ) :
    (∑ a ∈ U, ∑ A ∈ (U.erase a).powersetCard j, f (insert a A)) =
      (j + 1 : ℝ) * ∑ A ∈ U.powersetCard (j + 1), f A := by
  classical
  let Y := U.powersetCard (j + 1)
  have hfiber (a : α) (ha : a ∈ U) :
      (∑ A ∈ (U.erase a).powersetCard j, f (insert a A)) =
        ∑ B ∈ Y.filter (fun B ↦ a ∈ B), f B := by
    refine Finset.sum_nbij' (insert a) (fun B ↦ B.erase a) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro A hA
      obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hA
      obtain ⟨hsub, hnot⟩ := Finset.subset_erase.mp hs
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset ha hsub,
        by rw [Finset.card_insert_of_notMem hnot, hc]⟩, Finset.mem_insert_self _ _⟩
    · intro B hB
      obtain ⟨hY, hab⟩ := Finset.mem_filter.mp hB
      obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hY
      apply Finset.mem_powersetCard.mpr
      exact ⟨Finset.erase_subset_erase a hsub, by rw [Finset.card_erase_of_mem hab, hc]; omega⟩
    · intro A hA
      exact Finset.erase_insert (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hA).1).2
    · intro B hB
      exact Finset.insert_erase (Finset.mem_filter.mp hB).2
  calc
    _ = ∑ a ∈ U, ∑ B ∈ Y.filter (fun B ↦ a ∈ B), f B := Finset.sum_congr rfl hfiber
    _ = ∑ B ∈ Y, ∑ _a ∈ B, f B := by
      apply Finset.sum_comm' (s' := id)
      intro a B
      change a ∈ U ∧ B ∈ Y.filter (fun B ↦ a ∈ B) ↔ a ∈ B ∧ B ∈ Y
      rw [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.2.2,h.2.1⟩,
        fun h ↦ ⟨(Finset.mem_powersetCard.mp h.2).1 h.1,h.2,h.1⟩⟩
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B hB
      rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hB).2, Nat.cast_add,
        Nat.cast_one]

lemma sampleMean_succ (U : Finset α) (j : ℕ) (hj : j < U.card) (f : Finset α → ℝ) :
    sampleMean U (j + 1) f =
      𝔼 a ∈ U, sampleMean (U.erase a) j (fun A ↦ f (insert a A)) := by
  classical
  let c := (U.card - 1).choose j
  have hc (a : α) (ha : a ∈ U) : ((U.erase a).powersetCard j).card = c := by
    simp [c, Finset.card_erase_of_mem ha]
  have hn : U.card - 1 + 1 = U.card := by omega
  have hcard : (U.card : ℝ) * c = ((U.powersetCard (j + 1)).card : ℝ) * (j + 1) := by
    have h := Nat.add_one_mul_choose_eq (U.card - 1) j
    rw [hn] at h
    exact_mod_cast (show U.card * c = (U.powersetCard (j + 1)).card * (j + 1) by
      rwa [Finset.card_powersetCard])
  simp only [sampleMean, Finset.expect_eq_sum_div_card]
  have hsum : (∑ a ∈ U, (∑ A ∈ (U.erase a).powersetCard j, f (insert a A)) /
      (((U.erase a).powersetCard j).card : ℝ)) =
      (∑ a ∈ U, ∑ A ∈ (U.erase a).powersetCard j, f (insert a A)) / (c : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hc a ha]
  rw [hsum, div_div, mul_comm (c : ℝ), hcard, sum_distinguished,
    mul_comm ((U.powersetCard (j + 1)).card : ℝ), mul_div_mul_left _ _ (by positivity)]

section Uniform

variable [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]

omit [DecidableEq α] in
lemma integral_uniform_finset (U : Finset α) (f : α → ℝ) :
    (∫ a, f a ∂(uniformOn (U : Set α))) = 𝔼 a ∈ U, f a := by
  classical
  rw [uniformOn, ProbabilityTheory.cond, integral_smul_measure, Measure.count_apply_finset]
  have hf : IntegrableOn f (U : Set α) Measure.count := IntegrableOn.finset
  rw [setIntegral_finset U hf, Finset.expect_eq_sum_div_card, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]
  simp [MeasureTheory.measureReal_def]

omit [DecidableEq α] in
lemma centered_step_mgf (U : Finset α) (hU : U.Nonempty) (g : α → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (hg : ∀ a ∈ U, ∀ b ∈ U, |g a - g b| ≤ d) (l : ℝ) :
    (𝔼 a ∈ U, Real.exp (l * (g a - (𝔼 b ∈ U, g b)))) ≤ Real.exp (l ^ 2 * d ^ 2 / 2) := by
  classical
  let μ := uniformOn (U : Set α)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn U.finite_toSet hU
  obtain ⟨a, ha⟩ := hU
  have hab : ∀ᵐ x ∂μ, g x ∈ Set.Icc (g a - d) (g a + d) := by
    apply ae_cond_of_forall_mem U.measurableSet
    intro x hx
    have hl := abs_le.mp (hg x hx a ha)
    exact ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have bound := (hasSubgaussianMGF_of_mem_Icc (X := g) AEMeasurable.of_discrete hab).mgf_le l
  have hspan : g a + d - (g a - d) = 2 * d := by ring
  rw [hspan] at bound
  have hright : (((‖2 * d‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * l ^ 2 / 2 = l ^ 2 * d ^ 2 / 2 := by
    push_cast
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  unfold ProbabilityTheory.mgf at bound
  simp only [μ, integral_uniform_finset] at bound
  rw [hright] at bound
  exact bound

/-- Azuma's moment estimate under uniform sampling without replacement. -/
theorem sampleMean_mgf (U : Finset α) (k : ℕ) (hk : k ≤ U.card)
    (f : Finset α → ℝ) (d : ℝ) (hd : 0 ≤ d) (hf : ExchangeBound f d) (l : ℝ) :
    sampleMean U k (fun A ↦ Real.exp (l * (f A - sampleMean U k f))) ≤
      Real.exp (l ^ 2 * k * d ^ 2 / 2) := by
  induction k generalizing U f with
  | zero => simp [sampleMean]
  | succ j ih =>
    have hj : j < U.card := hk
    let g : α → ℝ := fun a ↦ sampleMean (U.erase a) j (fun A ↦ f (insert a A))
    let M := sampleMean U (j + 1) f
    let C := Real.exp (l ^ 2 * j * d ^ 2 / 2)
    have hM : M = 𝔼 a ∈ U, g a := sampleMean_succ U j hj f
    have hU : U.Nonempty := Finset.card_pos.mp (by omega)
    have hg : ∀ a ∈ U, ∀ b ∈ U, |g a - g b| ≤ d := by
      intro a ha b hb
      exact child_means_exchange U j f d hd hf a b ha hb hj
    have hstep : (𝔼 a ∈ U, Real.exp (l * (g a - M))) ≤ Real.exp (l ^ 2 * d ^ 2 / 2) := by
      rw [hM]
      exact centered_step_mgf U hU g d hd hg l
    change sampleMean U (j + 1) (fun A ↦ Real.exp (l * (f A - M))) ≤ _
    rw [sampleMean_succ U j hj (fun A ↦ Real.exp (l * (f A - M)))]
    calc
      _ = 𝔼 a ∈ U, Real.exp (l * (g a - M)) *
          sampleMean (U.erase a) j (fun A ↦ Real.exp (l * (f (insert a A) - g a))) := by
        apply Finset.expect_congr rfl
        intro a _
        unfold sampleMean
        rw [Finset.mul_expect]
        apply Finset.expect_congr rfl
        intro A _
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ 𝔼 a ∈ U, Real.exp (l * (g a - M)) * C := by
        apply Finset.expect_le_expect
        intro a ha
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have hj' : j ≤ (U.erase a).card := by
          rw [Finset.card_erase_of_mem ha]
          omega
        exact ih (U.erase a) hj' (fun A ↦ f (insert a A)) (hf.preinsert a)
      _ = (𝔼 a ∈ U, Real.exp (l * (g a - M))) * C := (Finset.expect_mul _ _ _).symm
      _ ≤ Real.exp (l ^ 2 * d ^ 2 / 2) * C :=
        mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
      _ = _ := by
        dsimp [C]
        rw [← Real.exp_add, Nat.cast_succ]
        apply congrArg Real.exp
        ring

end Uniform

lemma subset_law_eq_uniform_finset (n k : ℕ) :
    kSubsetLaw n k = uniformOn (((Finset.univ : Finset (Fin n)).powersetCard k :
      Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
  unfold kSubsetLaw
  congr 1
  ext S
  simp

/-- The neighborhood size under the uniform subset law has an Azuma tail about its exact mean. -/
theorem azuma_Lk_checked {m n : ℕ} (P : Fin n → Finset (Fin m)) (ΔR : ℕ)
    (hΔR : ∀ i, (P i).card ≤ ΔR) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∀ ε : ℝ, 0 < ε →
      (kSubsetLaw n k).real
          {S | ε < (Lk P S : ℝ) - ∫ T, (Lk P T : ℝ) ∂(kSubsetLaw n k)} ≤
        Real.exp (-(ε ^ 2 / (2 * (k : ℝ) * (ΔR : ℝ) ^ 2)))) ∧
    (∀ r : ℝ,
      (kSubsetLaw n k).real {S | r < (Lk P S : ℝ)} ≤
        Real.exp (-((max (r - ∫ T, (Lk P T : ℝ) ∂(kSubsetLaw n k)) 0) ^ 2 /
          (2 * (k : ℝ) * (ΔR : ℝ) ^ 2)))) := by
  classical
  let μ := kSubsetLaw n k
  let f : Finset (Fin n) → ℝ := fun S ↦ Lk P S
  let E := ∫ S, f S ∂μ
  let U : Finset (Fin n) := Finset.univ
  have hU : k ≤ U.card := by simpa [U] using hkn
  have hμ : μ = uniformOn ((U.powersetCard k : Finset (Finset (Fin n))) : Set (Finset (Fin n))) :=
    subset_law_eq_uniform_finset n k
  let : IsProbabilityMeasure μ := hμ ▸ isProbabilityMeasure_uniformOn
    (U.powersetCard k).finite_toSet (Finset.powersetCard_nonempty.mpr hU)
  have hmean (g : Finset (Fin n) → ℝ) : (∫ S, g S ∂μ) = sampleMean U k g := by
    rw [hμ, integral_uniform_finset, sampleMean]
  have hcenter (ε : ℝ) (hε : 0 < ε) :
      μ.real {S | ε < f S - E} ≤ Real.exp (-(ε ^ 2 / (2 * (k : ℝ) * (ΔR : ℝ) ^ 2))) := by
    by_cases hd : ΔR = 0
    · simpa only [hd, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
        div_zero, neg_zero, Real.exp_zero] using
        (measureReal_le_one (μ := μ) (s := {S | ε < f S - E}))
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hdpos : (0 : ℝ) < (ΔR : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    let l := ε / ((k : ℝ) * (ΔR : ℝ) ^ 2)
    have hl : 0 ≤ l := by positivity
    have hbound := sampleMean_mgf U k hU f (ΔR : ℝ) (by positivity) (Lk_exchange_bound P ΔR hΔR) l
    have hmgf : mgf (fun S ↦ f S - E) μ l ≤ Real.exp (l ^ 2 * (k : ℝ) * (ΔR : ℝ) ^ 2 / 2) := by
      unfold mgf
      rw [hmean]
      have hE : E = sampleMean U k f := hmean f
      rw [hE]
      exact hbound
    have hcher := measure_ge_le_exp_mul_mgf (X := fun S ↦ f S - E) (μ := μ) ε hl
      Integrable.of_finite
    have hs : {S : Finset (Fin n) | ε < f S - E} ⊆ {S | ε ≤ f S - E} := by
      intro S h
      change ε ≤ f S - E
      exact le_of_lt (show ε < f S - E from h)
    calc
      μ.real {S | ε < f S - E} ≤ μ.real {S | ε ≤ f S - E} :=
        measureReal_mono hs (measure_ne_top _ _)
      _ ≤ Real.exp (-l * ε) * mgf (fun S ↦ f S - E) μ l := hcher
      _ ≤ Real.exp (-l * ε) * Real.exp (l ^ 2 * (k : ℝ) * (ΔR : ℝ) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = Real.exp (-(ε ^ 2 / (2 * (k : ℝ) * (ΔR : ℝ) ^ 2))) := by
        rw [← Real.exp_add]
        apply congrArg Real.exp
        dsimp [l]
        field_simp <;> ring
  change (∀ ε : ℝ, 0 < ε → μ.real {S | ε < f S - E} ≤ _) ∧
    (∀ r : ℝ, μ.real {S | r < f S} ≤
      Real.exp (-((max (r - E) 0) ^ 2 / (2 * (k : ℝ) * (ΔR : ℝ) ^ 2))))
  refine ⟨hcenter, fun r ↦ ?_⟩
  by_cases hr : r ≤ E
  · rw [max_eq_right (sub_nonpos.mpr hr), zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_div, neg_zero, Real.exp_zero]
    exact measureReal_le_one
  · rw [max_eq_left (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hr)))]
    have hevent : {S | r < f S} = {S | r - E < f S - E} := by
      ext S
      exact (sub_lt_sub_iff_right E).symm
    rw [hevent]
    exact hcenter (r - E) (sub_pos.mpr (lt_of_not_ge hr))

#print axioms sampleMean_succ
#print axioms centered_step_mgf
#print axioms sampleMean_mgf
#print axioms azuma_Lk_checked

end ProdMomentConc.Azuma

end

namespace ProdMomentConc

/-- **Azuma estimate for the neighbourhood size `L_k`** (§A.2).
Saks, Srinivasan, Valieva, *Concentration from Product Moments via an Additional Element of
Randomness*, arXiv:2608.04125 (held version, sha256 5218e9d0…), §A.2 (proof of Lemma A.2 (ii)), p.35.

If every output reads at most `ΔR` underlying variables and `I` is a uniformly random `k`-subset
of `[n]` (`1 ≤ k ≤ n`), then for every `ε > 0`, `Pr[L_k − E L_k > ε] ≤ exp(−ε²/(2kΔR²))`, and
for every threshold `r`, `Pr[L_k > r] ≤ exp(−(r − E[L_k])₊²/(2kΔR²))`.

**Formalization Note.** `L_k = Lk P I` with `I ∼ kSubsetLaw n k`; `E L_k` is the Bochner integral
of the bounded function `Lk P` against this finite measure. `(x)₊ = max x 0`. The threshold `r`
is any real number (in the paper it is the independence parameter). The Doob martingale of the
paper's proof is not part of the statement. -/
theorem _root_.solution {m n : ℕ} (P : Fin n → Finset (Fin m)) (ΔR : ℕ)
    (hΔR : ∀ i, (P i).card ≤ ΔR) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∀ ε : ℝ, 0 < ε →
      (kSubsetLaw n k).real
          {S | ε < (Lk P S : ℝ) - ∫ T, (Lk P T : ℝ) ∂(kSubsetLaw n k)} ≤
        Real.exp (-(ε ^ 2 / (2 * (k : ℝ) * (ΔR : ℝ) ^ 2)))) ∧
    (∀ r : ℝ,
      (kSubsetLaw n k).real {S | r < (Lk P S : ℝ)} ≤
        Real.exp (-((max (r - ∫ T, (Lk P T : ℝ) ∂(kSubsetLaw n k)) 0) ^ 2 /
          (2 * (k : ℝ) * (ΔR : ℝ) ^ 2)))) := @ProdMomentConc.Azuma.azuma_Lk_checked m n P ΔR hΔR k hk hkn

end ProdMomentConc

#print axioms solution
