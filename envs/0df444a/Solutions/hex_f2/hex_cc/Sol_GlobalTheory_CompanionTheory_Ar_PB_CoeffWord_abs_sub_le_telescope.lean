-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CoeffWord.abs_sub_le_telescope
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:05:30.119812+00:00
-- url     : https://prove2.me/submissions/eeec266d-67ab-4b59-85f8-cda41f1f8ddc

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_35.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionVerticalPerturbationBoundStatement
import Definitions.hex_9a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralLogNormRatEqBaseStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_d7.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormIntegralVerticalInvarianceStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_ee.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationHeightIndependence
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
theorem _root_.solution (II : IntersectionSystem) (hII : IsFullIntersectionSystem II)
    {P : Ideal (MRing ι)} {D : ℕ} (hP : IsArithVar P (D + 1)) (A B : Fin (D + 1) → HermLine ι)
    (hA : ∀ j, IsSmoothHerm (A j)) (hB : ∀ j, IsSmoothHerm (B j)) (M : ℝ)
    (h : ∀ (k : Fin (D + 1)) (E : Fin D → HermLine ι), (∀ i, ∃ r, E i = A r ∨ E i = B r) →
      |II K ι P (D + 1) (Fin.snoc E (A k)) - II K ι P (D + 1) (Fin.snoc E (B k))| ≤ M) :
    |II K ι P (D + 1) A - II K ι P (D + 1) B| ≤ ((D : ℝ) + 1) * M := by
  classical
  let X : ℕ → Fin (D + 1) → HermLine ι := fun k i => if (i : ℕ) < k then B i else A i
  have hX : ∀ k j, IsSmoothHerm (X k j) := by
    intro k j
    simp only [X]
    split_ifs
    · exact hB j
    · exact hA j
  have hsym := (hII.1 K ι).1
  have step : ∀ k (hk : k < D + 1), |II K ι P (D + 1) (X k) - II K ι P (D + 1) (X (k + 1))| ≤ M := by
    intro k hk
    let kk : Fin (D + 1) := ⟨k, hk⟩
    let τ : Equiv.Perm (Fin (D + 1)) := Equiv.swap kk (Fin.last D)
    let E : Fin D → HermLine ι := fun i => X k (τ i.castSucc)
    have hτl : τ (Fin.last D) = kk := Equiv.swap_apply_right _ _
    have e1 : X k ∘ τ = Fin.snoc E (A kk) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [hτl, X, kk]
      · simp [E]
    have e2 : X (k + 1) ∘ τ = Fin.snoc E (B kk) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [hτl, X, kk]
      · have hne : τ i.castSucc ≠ kk := fun e => by
          have : τ i.castSucc = τ (Fin.last D) := e.trans hτl.symm
          exact (Fin.castSucc_lt_last i).ne (τ.injective this)
        have hne' : ((τ i.castSucc : Fin (D + 1)) : ℕ) ≠ k := fun e => hne (Fin.ext e)
        simp only [Function.comp, Fin.snoc_castSucc, E, X]
        by_cases h1 : ((τ i.castSucc : Fin (D + 1)) : ℕ) < k
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
    rw [← hsym P _ (X k) τ hP (hX k), ← hsym P _ (X (k + 1)) τ hP (hX (k + 1)), e1, e2]
    refine h kk E fun i => ⟨τ i.castSucc, ?_⟩
    simp only [E, X]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have ind : ∀ k, k ≤ D + 1 → |II K ι P (D + 1) (X 0) - II K ι P (D + 1) (X k)| ≤ (k : ℝ) * M := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨a1, a2⟩ := abs_le.1 (ih (by omega))
      obtain ⟨c1, c2⟩ := abs_le.1 (step k (by omega))
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have h0 : X 0 = A := by
    funext i
    simp [X]
  have h1 : X (D + 1) = B := by
    funext i
    simp [X, i.isLt]
  have := ind (D + 1) le_rfl
  rw [h0, h1] at this
  simpa using this
end GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
