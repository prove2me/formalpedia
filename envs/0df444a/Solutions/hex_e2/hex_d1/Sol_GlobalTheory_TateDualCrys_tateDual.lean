-- Prove2me | solution 1 for GlobalTheory.TateDualCrys.tateDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:28:48.435613+00:00
-- url     : https://prove2.me/submissions/c8e0d5bf-016b-4dad-adff-aabdc2ecb9a2

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_f5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingMapsIntoGoodExtension
import Definitions.hex_5c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsOfConjugatesMem
import Definitions.hex_d1.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDataProperties
import Definitions.hex_60.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysIffOfTwist
import Definitions.hex_d6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdemNotMemFilVOne
import Definitions.hex_9f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineIffMemH1f
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PrimeTypeRows
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationOverSumChar
import Definitions.hex_e1.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CrystallineCyclotomic
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiCrysOfConstituent
import Definitions.hex_b4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfInvariant
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemMaxUnramifiedOfCrystallineRatio
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_d1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpIffMultNeZero
import Definitions.hex_23.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepresentationHomFiniteDimensional
import Definitions.hex_b4.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSummandAndDualFromInverseCharacterTwiStatement
import Definitions.hex_e5.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpanStatement
import Definitions.hex_ee.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingsRegularPhiSurjectiveFilStatement
import Definitions.hex_9b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineAndJumps
import Theorems.hex_bc.hex_a6.Thm_GlobalTheory_TateDualCrys_fracInv_of_tied
import Theorems.hex_38.hex_c9.Thm_GlobalTheory_TateDualCrys_lineUnit_of_tied
import Theorems.hex_22.hex_f7.Thm_GlobalTheory_TateDualCrys_matRep_apply
import Theorems.hex_fd.hex_e4.Thm_GlobalTheory_TateDualCrys_dot_dual
import Theorems.hex_cf.hex_e9.Thm_GlobalTheory_CycPow_cyc_zpow_crys_dR_jump
import Theorems.hex_a4.hex_7f.Thm_GlobalTheory_DRDual_twisted_dual_deRham
import Theorems.hex_28.hex_a8.Thm_GlobalTheory_RegularRing_dualCrys
import Theorems.hex_d7.hex_22.Thm_GlobalTheory_RegularRing_isDomain_of_tied
import Theorems.hex_8f.hex_7b.Thm_GlobalTheory_RegularRing_quotCrys
import Theorems.hex_5f.hex_dc.Thm_GlobalTheory_RegularRing_subCrys
import Theorems.hex_a4.hex_ec.Thm_GlobalTheory_RegularRing_tensorCrys
import Theorems.hex_c7.hex_4e.Thm_GlobalTheory_SummandJumps_matRep_apply
import Theorems.hex_7e.hex_44.Thm_GlobalTheory_T_isDeRham_of_isCrystalline_span
import Theorems.hex_dd.hex_4b.Thm_GlobalTheory_TwistCrys_isCrys_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TateDualCrys
open GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.RegularRing
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
namespace GlobalTheory.TateDualCrys
theorem _root_.solution (T : LocTied l P AI) (K LL : FinExt l)
    (hs : Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) = Module.finrank ℚ_[l] ↥K.1) {k : ℕ}
    (M M' : ↥(GK K) →* Matrix (Fin k) (Fin k) ↥LL.1)
    (hM : ∀ g, M' g = ((cycLL (P.PD K) ↥LL.1 g : (↥LL.1)ˣ) : ↥LL.1) • (M g⁻¹).transpose)
    (hc : IsCrys (P.PD K) (matRep M)) :
    IsCrys (P.PD K) (matRep M') ∧ ∀ (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (a : ℤ),
      multV (P.PD K) (matRep M') τ a = multV (P.PD K) (matRep M) τ (-a - 1) := by
  have := LL.2
  have : IsDomain P.R.B := isDomain_of_tied T K
  have hf := fracInv_of_tied T K
  have hu := lineUnit_of_tied T K
  constructor
  · have h1 : IsCrys (P.PD K) (matRep (dualM M)) := by
      refine subCrys (P.PD K) ↥LL.1 hf _ _ _ _ (dotProductEquiv ↥LL.1 (Fin k)).toLinearMap ?_
        (dotProductEquiv ↥LL.1 (Fin k)).injective (dualCrys (P.PD K) ↥LL.1 hf hu _ _ hc)
      intro g x
      refine LinearMap.ext fun y => ?_
      change (M g⁻¹).transpose.mulVec x ⬝ᵥ y = x ⬝ᵥ (M g⁻¹).mulVec y
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    refine GlobalTheory.TwistCrys.isCrys_twist (P.PD K) (tensorCrys (P.PD K) ↥LL.1 hf hu)
      (quotCrys (P.PD K) ↥LL.1 hf hu) (matRep (dualM M)) (matRep M')
      (WeaklyAdmissibleFiltrations.charRep (cycLL (P.PD K) ↥LL.1 ^ (1 : ℤ))) (fun g => ((cycLL (P.PD K) ↥LL.1 g : (↥LL.1)ˣ) : ↥LL.1))
      LinearMap.id 1 rfl (fun g x => ?_) (fun g x => ?_)
      (GlobalTheory.CycPow.cyc_zpow_crys_dR_jump l P AI T K LL 1).1 h1
    · rw [zpow_one]; rfl
    · rw [matRep_apply, hM, Matrix.smul_mulVec]; rfl
  · intro τ a
    have h := (GlobalTheory.DRDual.twisted_dual_deRham l P AI T K LL _ (matRep M) _ (matRep M')
      (dotProductEquiv ↥LL.1 (Fin k)).toLinearMap 1 (dotProductEquiv ↥LL.1 (Fin k)).bijective
      (fun g x y => by
        change (M g).mulVec x ⬝ᵥ (M' g).mulVec y = _ * (x ⬝ᵥ y)
        rw [hM, Matrix.smul_mulVec, dotProduct_smul, dot_dual, zpow_one, smul_eq_mul])
      (GlobalTheory.T.isDeRham_of_isCrystalline_span l P AI T K LL _ _ hc).1).2 τ (-a - 1) hs
    rwa [show -(-a - 1) - 1 = a by ring] at h
end GlobalTheory.TateDualCrys
