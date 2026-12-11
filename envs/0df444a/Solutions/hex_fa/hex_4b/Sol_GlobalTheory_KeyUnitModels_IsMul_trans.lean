-- Prove2me | solution 1 for GlobalTheory.KeyUnitModels.IsMul.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-11T04:58:26.036992+00:00
-- url     : https://prove2.me/submissions/a4af854c-c843-45ac-9681-6d93937d030f

import Mathlib
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FibreFramesOnModels
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PushInvertibleModelOfIso
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModelBaseChangeOverring
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_42.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSecPullNonzeroOnFibres
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
import Theorems.hex_be.hex_32.Thm_GlobalTheory_KeyUnitModels_constFn_mul
import Theorems.hex_61.hex_bd.Thm_GlobalTheory_KS_InvField_constFn_mul
import Theorems.hex_a4.hex_74.Thm_GlobalTheory_KS_InvHom_constFn_mul
import Theorems.hex_8d.hex_67.Thm_GlobalTheory_KeyPow_constFn_mul
import Theorems.hex_8f.hex_dd.Thm_GlobalTheory_ThetaClassical_constFn_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyUnitModels
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
variable {R : Type} [CommRing R]
variable {X : Over (Sp R)} {L : LB X.left}
namespace GlobalTheory.KeyUnitModels
namespace IsMul
theorem _root_.solution {s t u : L.Sec} {a b : R} (h₁ : IsMul (X := X) s a t) (h₂ : IsMul (X := X) t b u) :
    IsMul (X := X) s (a * b) u := fun i => by
  rw [h₁ i, h₂ i, constFn_mul, _root_.mul_assoc]
end IsMul
end GlobalTheory.KeyUnitModels
