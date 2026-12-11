-- Prove2me | Theorems.hex_1c.hex_6d.Thm_GlobalTheory_KeyUnitModels_prod_const_mul
-- name    : GlobalTheory.KeyUnitModels.prod_const_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T16:05:52.967667+00:00
-- url     : https://prove2.me/theorems/1c6dfda1-eeba-585b-b1ec-92f8b515f10b
-- title:
--   Key Unit Models: prod const mul
-- statement:
--   The Key Unit Models construction uses the prod const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalisedModelUniformisationBaseChange.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalisedModelUniformisationBaseChange.lean#L56-L58

import Mathlib
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FibreFramesOnModels
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PushInvertibleModelOfIso
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModelBaseChangeOverring
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_42.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSecPullNonzeroOnFibres
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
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

theorem GlobalTheory.KeyUnitModels.prod_const_mul {A : Type*} [CommMonoid A] {N : ℕ} (c : A) (x : Fin N → A) :
    ∏ k, c * x k = c ^ N * ∏ k, x k := by sorry
