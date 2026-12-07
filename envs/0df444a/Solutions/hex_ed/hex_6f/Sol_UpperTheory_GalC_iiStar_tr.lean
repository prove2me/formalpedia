-- Prove2me | solution 1 for UpperTheory.GalC.iiStar_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:18:15.795727+00:00
-- url     : https://prove2.me/submissions/fa37d6a0-6ea8-4055-8107-9f698ecb6eb6

import Definitions.hex_63.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_OptInEqSome
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b2.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_KapSharpTr
import Theorems.hex_fc.hex_54.Thm_UpperTheory_GalC_iota_tr
import Theorems.hex_04.hex_09.Thm_UpperTheory_GalC_Qsp_tr
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} (Λ : CutD D)
set_option maxHeartbeats 1600000
variable {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] (S : RowSide D EE)
namespace UpperTheory.GalC
theorem _root_.solution : (sideTr Λ S).iiStar = S.iiStar := by
  have key : ∀ (f f' : S.Amb D.what₂.mu0 →ₗ[ℂ] EE) (Q Q' : Submodule ℂ (S.Amb D.what₂.mu0)), f = f' → Q = Q' →
      f.domRestrict Q ∘ₗ LinearMap.adjoint (f.domRestrict Q) = f'.domRestrict Q' ∘ₗ LinearMap.adjoint (f'.domRestrict Q') := by
    rintro _ _ _ _ rfl rfl; rfl
  exact key _ _ _ _ (iota_tr Λ S _) (Qsp_tr Λ S _)
end UpperTheory.GalC
