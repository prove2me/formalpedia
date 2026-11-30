-- Prove2me | solution 1 for MassiveChannels.GCE.capacity_eq_grandCanonical_entropy
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T01:10:35.230795+00:00
-- url     : https://prove2.me/submissions/55b26add-7a2a-4a95-a59f-a44edee8a4e8

import Mathlib
import Definitions.hex_85.hex_c0.Def_MassiveChannels_GCE_Model
import Theorems.hex_be.hex_a7.Thm_MassiveChannels_GCE_accessible_eq_holevo_of_orthogonal_pure
import Theorems.hex_23.hex_d3.Thm_MassiveChannels_GCE_fockEnsemble_mean_eq_rhoGCE
import Theorems.hex_70.hex_18.Thm_MassiveChannels_GCE_holevoQuantity_le_entropy_mean
import Theorems.hex_d0.hex_1f.Thm_QAlgorithms_Papers_Independent_Renew46_P35_cq_identity_and_holevo
import Theorems.hex_2e.hex_eb.Thm_QAlgorithms_Papers_Independent_Next46_P23_grand_canonical_variational


noncomputable section

namespace MassiveChannels.GCE

open scoped Matrix ComplexOrder
open QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P07
open QAlgorithms.Papers.Independent.Information100.P27 (shannon)
open QAlgorithms.Papers.Independent.Information100.P04 (Measurement)

open scoped MatrixOrder in
lemma effectProb_nonneg' {Q : Type} [Fintype Q] [DecidableEq Q] {M ρ : Matrix Q Q ℂ}
    (hM : M.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ effectProb M ρ := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  unfold effectProb
  have h := (hM.mul_mul_conjTranspose_same B).trace_nonneg
  have e : (M * (star B * B)).trace = (B * M * Bᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [e]
  exact (Complex.nonneg_iff.mp h).1

lemma vnEntropy_eq_entropy_div {Q : Type} [Fintype Q] [DecidableEq Q] (ρ : Matrix Q Q ℂ) :
    vnEntropy ρ =
      QAlgorithms.Papers.Independent.Information100.P56.entropy ρ / Real.log 2 := by
  unfold vnEntropy QAlgorithms.Papers.Independent.Information100.P56.entropy
  have hf : (fun x : ℝ => x * Real.logb 2 x) = fun x => (Real.log 2)⁻¹ * (x * Real.log x) := by
    funext x; rw [Real.logb]; ring
  rw [hf, cfc_const_mul (Real.log 2)⁻¹ _ _
    ((Matrix.finite_real_spectrum (A := ρ)).continuousOn _)]
  rw [Matrix.trace_smul, Complex.smul_re]
  ring

lemma expect_eq_ev {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (A ρ : Matrix Q Q ℂ) :
    QAlgorithms.Papers.Independent.Next46.P23.ev ρ A = expect A ρ := by
  unfold QAlgorithms.Papers.Independent.Next46.P23.ev effectProb expect
  rw [Matrix.trace_mul_comm]

lemma vnEntropy_le_rhoGCE {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (Ham Nop : Matrix Q Q ℂ) (hH : Ham.IsHermitian) (hN : Nop.IsHermitian)
    (hcomm : Ham * Nop = Nop * Ham) (beta mu : ℝ) (σ : Matrix Q Q ℂ)
    (hσ : IsDensityMatrix σ)
    (hE : expect Ham σ = expect Ham (rhoGCE Ham Nop beta mu))
    (hNN : expect Nop σ = expect Nop (rhoGCE Ham Nop beta mu)) :
    vnEntropy σ ≤ vnEntropy (rhoGCE Ham Nop beta mu) := by
  have hv := QAlgorithms.Papers.Independent.Next46.P23.grand_canonical_variational
    Ham Nop hH hN hcomm beta mu
  obtain ⟨-, -, hmax, -⟩ := hv
  have h := (hmax σ hσ (by rw [expect_eq_ev, expect_eq_ev]; exact hE)
    (by rw [expect_eq_ev, expect_eq_ev]; exact hNN)).1
  rw [vnEntropy_eq_entropy_div, vnEntropy_eq_entropy_div]
  exact div_le_div_of_nonneg_right h (Real.log_pos (by norm_num)).le

lemma mutualInfoBits_eq {α β : Type} [Fintype α] [Fintype β] (P : α × β → ℝ)
    (hP : ∀ z, 0 ≤ P z) :
    mutualInfoBits P = shannon (fun a => ∑ b, P (a, b)) + shannon (fun b => ∑ a, P (a, b)) -
      shannon P := by
  have key : ∀ a b, P (a, b) * Real.logb 2 (P (a, b) / ((∑ b', P (a, b')) * (∑ a', P (a', b))))
      = P (a, b) * Real.logb 2 (P (a, b)) - P (a, b) * Real.logb 2 (∑ b', P (a, b'))
        - P (a, b) * Real.logb 2 (∑ a', P (a', b)) := by
    intro a b
    rcases (hP (a, b)).eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 : 0 < ∑ b', P (a, b') := lt_of_lt_of_le h
        (Finset.single_le_sum (f := fun b' => P (a, b')) (fun b' _ => hP _) (Finset.mem_univ b))
      have h2 : 0 < ∑ a', P (a', b) := lt_of_lt_of_le h
        (Finset.single_le_sum (f := fun a' => P (a', b)) (fun a' _ => hP _) (Finset.mem_univ a))
      rw [Real.logb_div h.ne' (mul_pos h1 h2).ne', Real.logb_mul h1.ne' h2.ne']; ring
  unfold mutualInfoBits shannon
  simp_rw [key, Finset.sum_sub_distrib]
  rw [Fintype.sum_prod_type]
  have hA : ∑ a, ∑ b, P (a, b) * Real.logb 2 (∑ b', P (a, b')) =
      ∑ a, (∑ b, P (a, b)) * Real.logb 2 (∑ b', P (a, b')) := by
    simp [Finset.sum_mul]
  have hB : ∑ a, ∑ b, P (a, b) * Real.logb 2 (∑ a', P (a', b)) =
      ∑ b, (∑ a, P (a, b)) * Real.logb 2 (∑ a', P (a', b)) := by
    rw [Finset.sum_comm]; simp [Finset.sum_mul]
  rw [hA, hB]; ring

lemma shannon_comp_equiv {α β : Type} [Fintype α] [Fintype β] (f : β → ℝ) (τ : α ≃ β) :
    shannon (f ∘ τ) = shannon f := by
  unfold shannon
  congr 1
  exact Equiv.sum_comp τ (fun b => f b * Real.logb 2 (f b))

/-- The measured value inside `accessibleInformation`. -/
def measuredValue {X Q : Type} [Fintype X] [Fintype Q] [DecidableEq Q]
    (E : CQData X Q) (M : Measurement Q) : ℝ :=
  let joint : X × Fin M.outcomes → ℝ := fun z => E.prob z.1 * effectProb (M.effect z.2) (E.state z.1)
  shannon E.prob + shannon (fun y => ∑ x, joint (x, y)) - shannon joint

lemma accessibleInformation_eq_sSup {X Q : Type} [Fintype X] [Fintype Q] [DecidableEq Q]
    (E : CQData X Q) :
    accessibleInformation E = sSup {v | ∃ M : Measurement Q, v = measuredValue E M} := rfl

def trivialMeasurement (Q : Type) [Fintype Q] [DecidableEq Q] : Measurement Q where
  outcomes := 1
  positive := by decide
  effect := fun _ => 1
  valid := ⟨fun _ => Matrix.PosSemidef.one, by simp⟩

lemma measuredValue_le {X Q : Type} [Fintype X] [Fintype Q] [DecidableEq Q] [Nonempty X]
    [Nonempty Q] (E : CQData X Q) (hE : E.Valid) (M : Measurement Q) :
    measuredValue E M ≤ ensembleInformation E := by
  have hh := (QAlgorithms.Papers.Independent.Renew46.P35.cq_identity_and_holevo E hE).2
    M.outcomes M.effect (by convert M.valid)
  have hnn : ∀ z : X × Fin M.outcomes,
      0 ≤ QAlgorithms.Papers.Independent.Renew46.P35.measurementLaw E M.effect z := by
    intro z
    exact mul_nonneg (hE.1 _) (effectProb_nonneg' (M.valid.1 _) (hE.2.2 _).1)
  rw [mutualInfoBits_eq _ hnn] at hh
  have hmarg : (fun x => ∑ y,
      QAlgorithms.Papers.Independent.Renew46.P35.measurementLaw E M.effect (x, y)) = E.prob := by
    funext x
    unfold QAlgorithms.Papers.Independent.Renew46.P35.measurementLaw effectProb
    simp only
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, M.valid.2,
      Matrix.one_mul, (hE.2.2 x).2, Complex.one_re, mul_one]
  rw [hmarg] at hh
  exact hh

lemma accessibleInformation_le {X Q : Type} [Fintype X] [Fintype Q] [DecidableEq Q]
    [Nonempty X] [Nonempty Q] (E : CQData X Q) (hE : E.Valid) :
    accessibleInformation E ≤ ensembleInformation E := by
  rw [accessibleInformation_eq_sSup]
  refine csSup_le ⟨measuredValue E (trivialMeasurement Q), trivialMeasurement Q, rfl⟩ ?_
  rintro v ⟨M, rfl⟩
  exact measuredValue_le E hE M

/-- Relabel the classical index of an ensemble along an equivalence. -/
def reindexCQ {X Y Q : Type} (τ : Y ≃ X) (E : CQData X Q) : CQData Y Q :=
  ⟨E.prob ∘ τ, E.state ∘ τ⟩

lemma measuredValue_reindex {X Y Q : Type} [Fintype X] [Fintype Y] [Fintype Q] [DecidableEq Q]
    (τ : Y ≃ X) (E : CQData X Q) (M : Measurement Q) :
    measuredValue (reindexCQ τ E) M = measuredValue E M := by
  unfold measuredValue reindexCQ
  simp only
  rw [shannon_comp_equiv E.prob τ]
  have h2 : (fun y : Fin M.outcomes => ∑ x : Y,
      (E.prob ∘ τ) x * effectProb (M.effect y) ((E.state ∘ τ) x)) =
      (fun y => ∑ x : X, E.prob x * effectProb (M.effect y) (E.state x)) := by
    funext y
    exact Equiv.sum_comp τ (fun x => E.prob x * effectProb (M.effect y) (E.state x))
  have h3 : (fun z : Y × Fin M.outcomes =>
      (E.prob ∘ τ) z.1 * effectProb (M.effect z.2) ((E.state ∘ τ) z.1)) =
      (fun z : X × Fin M.outcomes => E.prob z.1 * effectProb (M.effect z.2) (E.state z.1)) ∘
        (τ.prodCongr (Equiv.refl _)) := by
    funext z; rfl
  rw [h2, h3, shannon_comp_equiv]

lemma accessibleInformation_reindex {X Y Q : Type} [Fintype X] [Fintype Y] [Fintype Q]
    [DecidableEq Q] (τ : Y ≃ X) (E : CQData X Q) :
    accessibleInformation (reindexCQ τ E) = accessibleInformation E := by
  rw [accessibleInformation_eq_sSup, accessibleInformation_eq_sSup]
  simp_rw [measuredValue_reindex]

lemma reindex_valid {X Y Q : Type} [Fintype X] [Fintype Y] [Fintype Q]
    (τ : Y ≃ X) (E : CQData X Q) (hE : E.Valid) : (reindexCQ τ E).Valid := by
  refine ⟨fun y => hE.1 _, ?_, fun y => hE.2.2 _⟩
  rw [← hE.2.1]
  exact Equiv.sum_comp τ E.prob

lemma reindex_mean {X Y Q : Type} [Fintype X] [Fintype Y]
    (τ : Y ≃ X) (E : CQData X Q) : ensembleMean (reindexCQ τ E) = ensembleMean E := by
  unfold ensembleMean QAlgorithms.Papers.Independent.Information100.P27.average reindexCQ
  exact Equiv.sum_comp τ (fun x => (E.prob x : ℂ) • E.state x)

lemma mean_isDensity {X Q : Type} [Fintype X] [Fintype Q] (E : CQData X Q) (hE : E.Valid) :
    IsDensityMatrix (ensembleMean E) := by
  unfold ensembleMean QAlgorithms.Papers.Independent.Information100.P27.average
  refine ⟨Matrix.posSemidef_sum _ (fun x _ =>
    (hE.2.2 x).1.smul (Complex.zero_le_real.mpr (hE.1 x))), ?_⟩
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_smul, (hE.2.2 _).2, smul_eq_mul, mul_one]
  exact_mod_cast hE.2.1

end MassiveChannels.GCE

open scoped Matrix ComplexOrder
open QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P07
open MassiveChannels.GCE

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (Ham Nop : Matrix Q Q ℂ) (hH : Ham.IsHermitian)
    (hN : Nop.IsHermitian) (hcomm : Ham * Nop = Nop * Ham) (beta mu : ℝ) :
    let rho := rhoGCE Ham Nop beta mu
    IsGreatest (capacityValues Ham Nop (expect Ham rho) (expect Nop rho))
      (vnEntropy rho) ∧
    ∃ v : OrthonormalBasis Q ℂ (EuclideanSpace ℂ Q),
      IsJointEigenbasis Ham Nop v ∧
      Admissible Ham Nop (expect Ham rho) (expect Nop rho) (fockEnsemble rho v) ∧
      accessibleInformation (fockEnsemble rho v) = vnEntropy rho := by
  intro rho
  obtain ⟨⟨v, hv⟩, hall⟩ := fockEnsemble_mean_eq_rhoGCE Ham Nop hH hN hcomm beta mu
  obtain ⟨hval, hmean⟩ := hall v hv
  have hacc : accessibleInformation (fockEnsemble rho v) = vnEntropy rho := by
    obtain ⟨-, h1, h2, h3⟩ :=
      accessible_eq_holevo_of_orthogonal_pure v (fockEnsemble rho v).prob ⟨hval.1, hval.2.1⟩
    refine h1.trans (h2.trans (h3.trans ?_))
    exact congrArg vnEntropy hmean
  have hadm : Admissible Ham Nop (expect Ham rho) (expect Nop rho) (fockEnsemble rho v) :=
    ⟨hval, by rw [hmean], by rw [hmean]⟩
  refine ⟨⟨?_, ?_⟩, v, hv, hadm, hacc⟩
  · refine ⟨Fintype.card Q, reindexCQ (Fintype.equivFin Q).symm (fockEnsemble rho v),
      ⟨reindex_valid _ _ hval, by rw [reindex_mean, hmean], by rw [reindex_mean, hmean]⟩, ?_⟩
    rw [accessibleInformation_reindex, hacc]
  · rintro w ⟨k, e, ⟨he, hEe, hNe⟩, rfl⟩
    have : Nonempty (Fin k) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := he.2.1
      simp at this
    calc accessibleInformation e ≤ ensembleInformation e := accessibleInformation_le e he
      _ ≤ vnEntropy (ensembleMean e) := holevoQuantity_le_entropy_mean e he
      _ ≤ vnEntropy rho := vnEntropy_le_rhoGCE Ham Nop hH hN hcomm beta mu _
          (mean_isDensity e he) hEe hNe
