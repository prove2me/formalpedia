-- Prove2me | solution 1 for GlobalTheory.KeyKa.KoszulEx.Resolves.ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:19:59.679132+00:00
-- url     : https://prove2.me/submissions/d52ef505-10cc-4444-ae11-08d8d252c91d

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfVanish
import Definitions.hex_d1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsUnitField
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_AlternatingSumChooseMulSubPow
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulSectionsExactAlgClosedPolarisedAVStatement
import Definitions.hex_5f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_JacNeZeroIffSpanEqMaximalIdeal
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKoszulTorsionTransversalSplitZeros
import Theorems.hex_8e.hex_df.Thm_GlobalTheory_KeyKa_KoszulEx_mulVec_inl
import Theorems.hex_cf.hex_6a.Thm_GlobalTheory_KeyKa_KoszulEx_mulVec_inr
import Theorems.hex_80.hex_40.Thm_GlobalTheory_KeyKa_KoszulEx_kosD_inl_empty
import Theorems.hex_c4.hex_6d.Thm_GlobalTheory_KeyKa_KoszulEx_kosD_single_ne
import Theorems.hex_92.hex_b1.Thm_GlobalTheory_KeyKa_KoszulEx_kosD_single_empty
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.KoszulEx
variable {K : Type} [CommRing K] {g d : ℕ} {N : ℕ → ℕ}
namespace GlobalTheory.KeyKa.KoszulEx
namespace Resolves
theorem _root_.solution {m : Fin g → ∀ j j', Matrix (Fin (N j)) (Fin (N j')) K} {ev : ∀ j, Matrix (Fin d) (Fin (N j)) K}
    (h : Resolves m (ev 0)) (hD : kosD m ev * kosD m ev = 0) : Ex (kosD m ev) := by
  classical
  obtain ⟨h₁, h₂, h₃⟩ := h
  intro v hv
  obtain ⟨w₀, hw₀⟩ := h₁ (Sum.elim (fun q => v (.inl q)) Fin.elim0) (funext fun p => by
    rcases p with p | p
    · exact (mulVec_inl m _ _ p).trans ((mulVec_inl m ev v p).symm.trans (congrFun hv _))
    · exact p.elim0)
  obtain ⟨c, hc⟩ := h₂ (fun a => v (.inr a))
  obtain ⟨F, hF₀, hF⟩ : ∃ F : ∀ I : Finset (Fin g), Fin (N I.card) → K, F ∅ = c ∧
      ∀ I, I ≠ ∅ → F I = fun k => w₀ (.inl ⟨I, k⟩) :=
    ⟨Function.update (fun I k => w₀ (.inl ⟨I, k⟩)) ∅ c, Function.update_self .., fun I h => Function.update_of_ne h ..⟩
  let w₁ : KIx g d N → K := Sum.elim (fun q => F q.1 q.2) (fun _ => 0)
  have e₁ : ∀ p, (kosD m ev).mulVec w₁ (.inl p) = (kosD (d := 0) m (fun _ => 0)).mulVec w₀ (.inl p) := by
    intro p
    rw [mulVec_inl, mulVec_inl]
    refine Finset.sum_congr rfl fun ⟨I, k⟩ _ => ?_
    by_cases hI : I = ∅
    · subst hI
      rw [kosD_inl_empty, zero_mul, zero_mul]
    · simp only [w₁, Sum.elim_inl, hF I hI]
  have e₂ : ∀ a, (kosD m ev).mulVec w₁ (.inr a) = v (.inr a) := by
    intro a
    rw [mulVec_inr, ← congrFun hc a, ← hF₀]
    rfl
  have e₃ : (kosD m ev).mulVec (v - (kosD m ev).mulVec w₁) = 0 := by
    rw [Matrix.mulVec_sub, hv, Matrix.mulVec_mulVec, hD, Matrix.zero_mulVec, sub_zero]
  obtain ⟨w, hw⟩ := h₃ (fun k => (v - (kosD m ev).mulVec w₁) (.inl ⟨∅, k⟩))
    (funext fun a => (mulVec_inr m ev _ a).symm.trans (congrFun e₃ _))
  let w₂ : KIx g d N → K := ∑ i, ∑ k : Fin (N 1), w i k • Pi.single (.inl ⟨{i}, k⟩) 1
  have e₄ : ∀ p, (kosD m ev).mulVec w₂ p = ∑ i, ∑ k : Fin (N 1), kosD m ev p (.inl ⟨{i}, k⟩) * w i k := by
    intro p
    simp only [w₂, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_single_one, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.col_apply, _root_.mul_comm]
  refine ⟨w₁ + w₂, funext fun p => ?_⟩
  rw [Matrix.mulVec_add, Pi.add_apply, e₄]
  rcases p with ⟨I, k⟩ | a
  · by_cases hI : I = ∅
    · subst hI
      have := congrFun hw k
      rw [Pi.sub_apply, sub_eq_iff_eq_add'] at this
      rw [this]
      congr 1
      refine Eq.trans ?_ (Finset.sum_apply (k : Fin (N 0)) Finset.univ fun i => (m i 0 1).mulVec (w i)).symm
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k' _ =>
        congrArg (· * w i k') (kosD_single_empty m ev k i k')
    · rw [e₁, ← hw₀ ⟨I, k⟩ hI]
      refine add_eq_left.2 (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k' _ => ?_)
      exact (congrArg (· * w i k') (kosD_single_ne m ev ⟨I, k⟩ hI i k')).trans (zero_mul _)
  · rw [e₂]
    simp [kosD]
end Resolves
end GlobalTheory.KeyKa.KoszulEx
