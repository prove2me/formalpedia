-- Prove2me | Theorems.hex_1a.hex_bb.Thm_GlobalTheory_ExtensionResolution_exists_smul_mem
-- name    : GlobalTheory.ExtensionResolution.exists_smul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:41:04.6329+00:00
-- url     : https://prove2.me/theorems/1abbd300-93df-564f-9c1b-b295d2797953
-- title:
--   Extension Resolution: exists smul mem
-- statement:
--   The Extension Resolution construction uses the exists smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsResolution.lean#L15-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsResolution.lean#L15-L42

import Definitions.hex_8e.hex_bf.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilUnr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_04.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ShiftMapsUpDown
import Definitions.hex_44.hex_3b.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_SymplHAddRight
import Definitions.hex_43.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsResolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.ExtensionResolution
variable {R K W : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower R K W]

theorem GlobalTheory.ExtensionResolution.exists_smul_mem (L : Submodule R W) (hL : Submodule.span K (L : Set W) = ⊤) (v : W) :
    ∃ c : R, c ≠ 0 ∧ c • v ∈ L := by sorry
