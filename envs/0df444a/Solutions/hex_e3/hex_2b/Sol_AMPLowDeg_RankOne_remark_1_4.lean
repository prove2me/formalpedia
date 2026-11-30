-- Prove2me | solution 1 for AMPLowDeg.RankOne.remark_1_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:36.765136+00:00
-- url     : https://prove2.me/submissions/40cc966b-734b-4173-8ff0-f32827f873d4

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib
import Theorems.hex_75.hex_47.Thm_AMPLowDeg_RankOne_cert_bound
import Theorems.hex_60.hex_78.Thm_AMPLowDeg_RankOne_lemma_a_7
import Theorems.hex_ce.hex_a0.Thm_AMPLowDeg_RankOne_attach_bound
import Theorems.hex_98.hex_84.Thm_AMPLowDeg_RankOne_vanish_aux
import Theorems.hex_5c.hex_fe.Thm_AMPLowDeg_RankOne_core_L2
import Theorems.hex_de.hex_d7.Thm_AMPLowDeg_RankOne_conn_card
import Theorems.hex_b7.hex_a8.Thm_AMPLowDeg_RankOne_tree_attached
import Theorems.hex_63.hex_1e.Thm_AMPLowDeg_RankOne_core_decomp
import Theorems.hex_9e.hex_2c.Thm_AMPLowDeg_RankOne_core_count
import Theorems.hex_20.hex_7c.Thm_AMPLowDeg_RankOne_post_regular

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLD_R14
open AMPLowDeg.RankOne

theorem absIdx_add {n : ℕ} (α β : Edge n → ℕ) : absIdx (α + β) = absIdx α + absIdx β := by
  simp [absIdx, Finset.sum_add_distrib]

theorem le_absIdx {n : ℕ} (α : Edge n → ℕ) (e : Edge n) : α e ≤ absIdx α :=
  Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)

theorem mem_multiIdx {n D : ℕ} (α : Edge n → ℕ) : α ∈ multiIdx n D ↔ absIdx α ≤ D := by
  unfold multiIdx
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro h e; have := le_absIdx α e; omega

theorem absIdx_eq_zero {n : ℕ} (α : Edge n → ℕ) : absIdx α = 0 ↔ α = 0 := by
  unfold absIdx
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h; funext e; exact h e (Finset.mem_univ e)
  · rintro rfl e _; rfl

theorem absIdx_zero {n : ℕ} : absIdx (0 : Edge n → ℕ) = 0 := by simp [absIdx]

theorem factIdx_zero {n : ℕ} : factIdx (0 : Edge n → ℕ) = 1 := by simp [factIdx]

theorem factIdx_pos {n : ℕ} (α : Edge n → ℕ) : 0 < factIdx α :=
  Finset.prod_pos fun e _ => Nat.factorial_pos _

theorem vertexSet_zero {n : ℕ} : vertexSet (0 : Edge n → ℕ) = ∅ := by
  simp [vertexSet]

theorem Ccum_zero (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s)
    (r : Fin n) (h : Fin n → ℝ) : Ccum π s r 0 h = eta π s (h r) := by
  obtain ⟨hP, -, -, -, -, -⟩ := post_regular π s hs
  unfold Ccum cum
  have hu : (Finset.univ : Finset (CumIdx (0 : Edge n → ℕ))) = {none} := by
    ext x
    rcases x with _ | ⟨e, k⟩
    · simp
    · exact absurd k.2 (by simp)
  have hat : IsAtom (Finset.univ : Finset (CumIdx (0 : Edge n → ℕ))) := by
    rw [hu]; exact Finset.isAtom_singleton none
  let _ : Unique (Finpartition (Finset.univ : Finset (CumIdx (0 : Edge n → ℕ)))) :=
    hat.uniqueFinpartition (P := Finpartition.indiscrete hat.1)
  rw [Fintype.sum_unique]
  have hd : (default : Finpartition (Finset.univ : Finset (CumIdx (0 : Edge n → ℕ)))) =
      Finpartition.indiscrete hat.1 := Subsingleton.elim _ _
  rw [hd, Finpartition.indiscrete_parts, Finset.card_singleton, Finset.prod_singleton]
  have hc : cumCoeff 1 = 1 := by simp [cumCoeff]
  rw [hc, one_mul]
  have : ∀ θ : Fin n → ℝ, ∏ j ∈ (Finset.univ : Finset (CumIdx (0 : Edge n → ℕ))),
      cumVars r 0 j θ = θ r := by
    intro θ; rw [hu, Finset.prod_singleton]; rfl
  simp_rw [this]
  exact integral_comp_eval (μ := fun i => post π s (h i)) (f := fun x : ℝ => x) (i := r)
    aestronglyMeasurable_id

theorem eta_continuous (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) :
    Continuous (eta π s) := by
  obtain ⟨-, -, -, hS, he, -⟩ := post_regular π s hs
  rw [he]; exact (hS 1).1.continuous

theorem marg_eta (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s)
    (r : Fin n) :
    ∫ w, (eta π s (Hfield s w r)) ^ 2 ∂(chanLaw π n) =
      ∫ p, (eta π s (s * p.1 + Real.sqrt s * p.2)) ^ 2 ∂(π.prod (gaussianReal 0 1)) := by
  have hψ : MeasurePreserving (Prod.map (fun x : Fin n → ℝ => x r) (fun x : Fin n → ℝ => x r))
      (chanLaw π n) (π.prod (gaussianReal 0 1)) :=
    (measurePreserving_eval (fun _ : Fin n => π) r).prod
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) r)
  have hc := eta_continuous π s hs
  rw [← hψ.map_eq, integral_map hψ.measurable.aemeasurable]
  · rfl
  · exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (eta π s (s * p.1 + Real.sqrt s * p.2)) ^ 2).aestronglyMeasurable

theorem sum_lintegral_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (f : ι → α → ENNReal) :
    ∑ i ∈ s, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑ i ∈ s, f i a ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    exact le_trans (add_le_add le_rfl ih) (le_lintegral_add _ _)

theorem const_arith (D g : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ((D : ℝ) + 1) ^ (2 * g) * (2 * (D : ℝ) + 1) ^ (36 * g) * (2 : ℝ) ^ (8 * g) * M ^ (16 * g) *
      (2 * ((D : ℝ) + 1)) ^ (10 * g) ≤
    ((2 : ℝ) ^ 54 * ((D : ℝ) + 1) ^ 48 * M ^ 16) ^ g := by
  simp only [pow_mul]
  rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h1 : (2 * (D : ℝ) + 1) ^ 36 ≤ (2 * ((D : ℝ) + 1)) ^ 36 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 36
  calc ((D : ℝ) + 1) ^ 2 * (2 * (D : ℝ) + 1) ^ 36 * 2 ^ 8 * M ^ 16 * (2 * ((D : ℝ) + 1)) ^ 10
      ≤ ((D : ℝ) + 1) ^ 2 * (2 * ((D : ℝ) + 1)) ^ 36 * 2 ^ 8 * M ^ 16 *
          (2 * ((D : ℝ) + 1)) ^ 10 := by gcongr
    _ = _ := by ring


/-- the summand of the certificate. -/
noncomputable def tt (π : Measure ℝ) {n : ℕ} (s : ℝ) (r : Fin n) (α : Edge n → ℕ) : ℝ :=
  (∫ w, (Aaux π s r α w) ^ 2 ∂(chanLaw π n)) / ((n : ℝ) ^ absIdx α * (factIdx α : ℝ))

theorem tt_nonneg (π : Measure ℝ) {n : ℕ} (s : ℝ) (r : Fin n) (α : Edge n → ℕ) :
    0 ≤ tt π s r α :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)

/-- Splitting the certificate sum: trees+zero (attached to the root), J-graphs through the root;
everything else vanishes. -/
theorem split_sum (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n D : ℕ) (r : Fin n) (s : ℝ) (hs : 0 < s) :
    ∑ α ∈ multiIdx n D, tt π s r α ≤
      ∑ α ∈ (multiIdx n D).filter (fun α => Attached {r} α), tt π s r α +
      ∑ α ∈ (multiIdx n D).filter (fun α => InJ α ∧ r ∈ vertexSet α), tt π s r α := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro α _
  have h0 := tt_nonneg π s r α
  by_cases hA : Attached {r} α
  · rw [if_pos hA]; split_ifs <;> linarith
  by_cases hJ : InJ α ∧ r ∈ vertexSet α
  · rw [if_pos hJ]; split_ifs <;> linarith
  rw [if_neg hA, if_neg hJ, add_zero]
  have hne : α ≠ 0 := by rintro rfl; exact hA Attached.zero
  have h1 : 1 ≤ absIdx α := by
    rcases Nat.eq_zero_or_pos (absIdx α) with h | h
    · exact absurd ((absIdx_eq_zero α).1 h) hne
    · exact h
  have hvan : r ∉ vertexSet α ∨ ¬ IsConnected α := by
    by_contra hc
    push Not at hc
    obtain ⟨hr, hcon⟩ := hc
    have hcard := conn_card n α hne hcon
    rcases Nat.lt_or_ge (vertexSet α).card (absIdx α + 1) with hlt | hge
    · apply hJ
      refine ⟨⟨hne, hcon, ?_⟩, hr⟩
      unfold excess; omega
    · exact hA (tree_attached n r α ⟨hne, hcon, by omega⟩ hr)
  have hz := vanish_aux π hmom n r s hs α h1 hvan
  unfold tt
  have : ∫ w, (Aaux π s r α w) ^ 2 ∂(chanLaw π n) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hz.mono fun w hw => by simp [hw])]
    simp
  rw [this, zero_div]

/-- The tree part (`α = 0` and trees through the root) is bounded by `E[η(H)²]`. -/
theorem tree_part (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n D : ℕ) (r : Fin n) (s : ℝ) (hs : 0 < s)
    (hF : ∫ p, (eta π s (s * p.1 + Real.sqrt s * p.2)) ^ 2 ∂(π.prod (gaussianReal 0 1)) ≤ s) :
    ∑ α ∈ (multiIdx n D).filter (fun α => Attached {r} α), tt π s r α ≤ s := by
  have hab := attach_bound π hmom n D r s hs hF 0
  simp only [zero_add, absIdx_zero, Nat.sub_zero, vertexSet_zero, Finset.empty_union,
    factIdx_zero, pow_zero, Nat.cast_one, mul_one, div_one] at hab
  simp_rw [Ccum_zero π s hs r] at hab
  rw [marg_eta π s hs r] at hab
  exact le_trans hab hF


/-- The J-part through the root, via the core decomposition. -/
theorem core_part (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n D : ℕ) (hn : 1 ≤ n) (r : Fin n) (s : ℝ) (hs : 0 < s)
    (hF : ∫ p, (eta π s (s * p.1 + Real.sqrt s * p.2)) ^ 2 ∂(π.prod (gaussianReal 0 1)) ≤ s)
    (hstab : ∫ p, (deriv (eta π s) (s * p.1 + Real.sqrt s * p.2)) ^ 2
      ∂(π.prod (gaussianReal 0 1)) ≤ 1) :
    ∑ α ∈ (multiIdx n D).filter (fun α => InJ α ∧ r ∈ vertexSet α), tt π s r α ≤
      ∑ g ∈ Finset.Icc 1 D, ((2 : ℝ) ^ 54 * ((D : ℝ) + 1) ^ 48 * MD π D ^ 16 / n) ^ g := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcd : ∀ α : Edge n → ℕ, InJ α ∧ r ∈ vertexSet α → ∃ γ F : Edge n → ℕ,
      IsRootedCore r γ ∧ Attached (vertexSet γ ∪ {r}) F ∧ α = γ + F ∧ excess γ = excess α :=
    fun α h => core_decomp n r α h.1 h.2
  choose! γf Ff hγ hFa hα hex using hcd
  set J := (multiIdx n D).filter (fun α => InJ α ∧ r ∈ vertexSet α) with hJ
  let C : ℕ → Finset (Edge n → ℕ) := fun g =>
    (multiIdx n D).filter (fun γ => IsRootedCore r γ ∧ excess γ = g)
  let Att : (Edge n → ℕ) → Finset (Edge n → ℕ) := fun γ =>
    (multiIdx n (D - absIdx γ)).filter (fun F => Attached (vertexSet γ ∪ {r}) F)
  let S := (Finset.Icc 1 D).sigma (fun g => (C g).sigma (fun γ => Att γ))
  let φ : (Edge n → ℕ) → (Σ _ : ℕ, Σ _ : (Edge n → ℕ), (Edge n → ℕ)) :=
    fun α => ⟨(excess α).toNat, γf α, Ff α⟩
  let u : (Σ _ : ℕ, Σ _ : (Edge n → ℕ), (Edge n → ℕ)) → ℝ := fun x => tt π s r (x.2.1 + x.2.2)
  have hu0 : ∀ x, 0 ≤ u x := fun x => tt_nonneg π s r _
  -- step 1: rewrite through φ
  have step1 : ∑ α ∈ J, tt π s r α = ∑ x ∈ J.image φ, u x := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro α hαJ
      rw [hJ, Finset.mem_filter] at hαJ
      simp only [u, φ]
      rw [← hα α hαJ.2]
    · intro α hαJ β hβJ hφ
      rw [Finset.mem_coe, hJ, Finset.mem_filter] at hαJ hβJ
      simp only [φ, Sigma.mk.injEq] at hφ
      obtain ⟨-, h2⟩ := hφ
      have h2' := (Sigma.mk.inj_iff.mp (eq_of_heq h2))
      rw [hα α hαJ.2, hα β hβJ.2, h2'.1, eq_of_heq h2'.2]
  -- step 2: image ⊆ S
  have step2 : J.image φ ⊆ S := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨α, hαJ, rfl⟩ := hx
    rw [hJ, Finset.mem_filter] at hαJ
    obtain ⟨hαM, hJα, hrα⟩ := hαJ
    have hαe := hα α ⟨hJα, hrα⟩
    have hadd : absIdx α = absIdx (γf α) + absIdx (Ff α) := by rw [← absIdx_add, ← hαe]
    rw [mem_multiIdx] at hαM
    have hcardpos : 0 < (vertexSet α).card := Finset.card_pos.mpr ⟨r, hrα⟩
    have hex1 : 1 ≤ excess α := hJα.2.2
    have hexD : excess α ≤ (D : ℤ) := by unfold excess; omega
    have htn : ((excess α).toNat : ℤ) = excess α := Int.toNat_of_nonneg (by omega)
    simp only [S, Finset.mem_sigma, Finset.mem_Icc, C, Att, Finset.mem_filter, mem_multiIdx, φ]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, hγ α ⟨hJα, hrα⟩, ?_⟩, by omega, hFa α ⟨hJα, hrα⟩⟩
    rw [hex α ⟨hJα, hrα⟩, htn]
  -- step 3: sum over S
  have step3 : ∑ x ∈ J.image φ, u x ≤ ∑ x ∈ S, u x :=
    Finset.sum_le_sum_of_subset_of_nonneg step2 (fun x _ _ => hu0 x)
  have step4 : ∑ x ∈ S, u x = ∑ g ∈ Finset.Icc 1 D, ∑ γ ∈ C g, ∑ F ∈ Att γ, tt π s r (γ + F) := by
    simp only [S, Finset.sum_sigma]; rfl
  -- step 5: bound each inner sum
  set B : ℕ → ℝ := fun g => ((D : ℝ) + 1) ^ (2 * g) * (2 * (D : ℝ) + 1) ^ (36 * g) *
      (2 : ℝ) ^ (8 * g) * MD π D ^ (16 * g) with hB
  have hB0 : ∀ g, 0 ≤ B g := fun g => by
    have : 0 ≤ MD π D := le_trans zero_le_one (le_max_left _ _)
    simp only [hB]; positivity
  have step5 : ∀ g ∈ Finset.Icc 1 D, ∑ γ ∈ C g, ∑ F ∈ Att γ, tt π s r (γ + F) ≤
      ((2 : ℝ) ^ 54 * ((D : ℝ) + 1) ^ 48 * MD π D ^ 16 / n) ^ g := by
    intro g hg
    rw [Finset.mem_Icc] at hg
    have inner : ∀ γ ∈ C g, ∑ F ∈ Att γ, tt π s r (γ + F) ≤ B g * (1 / (n : ℝ) ^ absIdx γ) := by
      intro γ hγC
      simp only [C, Finset.mem_filter, mem_multiIdx] at hγC
      obtain ⟨hγD, hγc, hγg⟩ := hγC
      have hab := attach_bound π hmom n D r s hs hF γ
      have hL2 := core_L2 π hmom n D g r s hs hstab γ hγc hγD hγg
      have hE0 : 0 ≤ ∫ w, (Ccum π s r γ (Hfield s w)) ^ 2 ∂(chanLaw π n) :=
        integral_nonneg fun _ => sq_nonneg _
      have hpow : (0 : ℝ) < (n : ℝ) ^ absIdx γ := by positivity
      have hfac : (1 : ℝ) ≤ (factIdx γ : ℝ) := by exact_mod_cast factIdx_pos γ
      refine le_trans hab ?_
      calc (∫ w, (Ccum π s r γ (Hfield s w)) ^ 2 ∂(chanLaw π n)) /
            ((n : ℝ) ^ absIdx γ * (factIdx γ : ℝ))
          ≤ (∫ w, (Ccum π s r γ (Hfield s w)) ^ 2 ∂(chanLaw π n)) / ((n : ℝ) ^ absIdx γ) := by
            apply div_le_div_of_nonneg_left hE0 hpow
            nlinarith
        _ ≤ B g / (n : ℝ) ^ absIdx γ := div_le_div_of_nonneg_right hL2 hpow.le
        _ = B g * (1 / (n : ℝ) ^ absIdx γ) := by ring
    calc ∑ γ ∈ C g, ∑ F ∈ Att γ, tt π s r (γ + F)
        ≤ ∑ γ ∈ C g, B g * (1 / (n : ℝ) ^ absIdx γ) := Finset.sum_le_sum inner
      _ = B g * ∑ γ ∈ C g, (1 / (n : ℝ) ^ absIdx γ) := by rw [Finset.mul_sum]
      _ ≤ B g * ((2 * ((D : ℝ) + 1)) ^ (10 * g) / (n : ℝ) ^ g) :=
          mul_le_mul_of_nonneg_left (core_count n D g r hg.1) (hB0 g)
      _ = (B g * (2 * ((D : ℝ) + 1)) ^ (10 * g)) / (n : ℝ) ^ g := by ring
      _ ≤ ((2 : ℝ) ^ 54 * ((D : ℝ) + 1) ^ 48 * MD π D ^ 16) ^ g / (n : ℝ) ^ g := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact const_arith D g (MD π D) (le_trans zero_le_one (le_max_left _ _))
      _ = _ := by rw [div_pow]
  calc ∑ α ∈ J, tt π s r α = ∑ x ∈ J.image φ, u x := step1
    _ ≤ ∑ x ∈ S, u x := step3
    _ = _ := step4
    _ ≤ _ := Finset.sum_le_sum step5


theorem coord_bound (π : Measure ℝ) [IsProbabilityMeasure π] (hmean : mean π ≠ 0)
    (hmom : AllMomentsFinite π) (n D : ℕ) (hn : 1 ≤ n) (r : Fin n)
    (f : MvPolynomial (Edge n) ℝ) (hf : f.totalDegree ≤ D) :
    ENNReal.ofReal (m2 π - qAMP π -
        ∑ g ∈ Finset.Icc 1 D, ((2 : ℝ) ^ 54 * ((D : ℝ) + 1) ^ 48 * MD π D ^ 16 / n) ^ g) ≤
      ∫⁻ w, ENNReal.ofReal ((MvPolynomial.eval (obs w.1 w.2) f - w.1 r) ^ 2) ∂(modelLaw π n) := by
  obtain ⟨-, hm0, hmq, -, -, hF, hstab⟩ := lemma_a_7 π hmean hmom
  have hs : 0 < qAMP π := lt_of_lt_of_le hm0 hmq
  have hcert := cert_bound π hmom n D r (qAMP π) hs f hf
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hcert
  have h1 := split_sum π hmom n D r (qAMP π) hs
  have h2 := tree_part π hmom n D r (qAMP π) hs hF.le
  have h3 := core_part π hmom n D hn r (qAMP π) hs hF.le hstab
  have : ∑ α ∈ multiIdx n D, (∫ w, (Aaux π (qAMP π) r α w) ^ 2 ∂(chanLaw π n)) /
      ((n : ℝ) ^ absIdx α * (factIdx α : ℝ)) = ∑ α ∈ multiIdx n D, tt π (qAMP π) r α := rfl
  rw [this]
  linarith

end AMPLD_R14

open AMPLD_R14 AMPLowDeg.RankOne in
theorem solution (π : Measure ℝ) [IsProbabilityMeasure π] (hmean : mean π ≠ 0)
    (hmom : AllMomentsFinite π) (n D : ℕ) (hn : 1 ≤ n) (hD : 1 ≤ D) :
    ENNReal.ofReal (m2 π - qAMP π -
        ∑ g ∈ Finset.Icc 1 D, ((2 : ℝ) ^ 54 * ((D : ℝ) + 1) ^ 48 * MD π D ^ 16 / n) ^ g) ≤
      mmseLD π n D := by
  unfold mmseLD
  refine le_iInf₂ fun f hf => ?_
  unfold ldRisk
  set c := ENNReal.ofReal (m2 π - qAMP π -
        ∑ g ∈ Finset.Icc 1 D, ((2 : ℝ) ^ 54 * ((D : ℝ) + 1) ^ 48 * MD π D ^ 16 / n) ^ g)
  have hsum : ∑ i : Fin n, c ≤ ∫⁻ w, ENNReal.ofReal
      (∑ i, (MvPolynomial.eval (obs w.1 w.2) (f i) - w.1 i) ^ 2) ∂(modelLaw π n) := by
    calc ∑ i : Fin n, c
        ≤ ∑ i : Fin n, ∫⁻ w, ENNReal.ofReal
            ((MvPolynomial.eval (obs w.1 w.2) (f i) - w.1 i) ^ 2) ∂(modelLaw π n) :=
          Finset.sum_le_sum fun i _ => coord_bound π hmean hmom n D hn i (f i) (hf i)
      _ ≤ ∫⁻ w, ∑ i, ENNReal.ofReal
            ((MvPolynomial.eval (obs w.1 w.2) (f i) - w.1 i) ^ 2) ∂(modelLaw π n) :=
          sum_lintegral_le _ _ _
      _ = _ := by
          congr 1; funext w
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn0 : (n : ENNReal) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  calc c = (n : ENNReal)⁻¹ * ((n : ENNReal) * c) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n), one_mul]
    _ ≤ _ := by gcongr
