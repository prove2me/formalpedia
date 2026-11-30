-- Prove2me | Theorems.hex_2b.hex_67.Thm_P2M_PositivityTheory_RgUd_Form_U_Shell_nabs_pow__463757226d79
-- name    : P2M_PositivityTheory_RgUd_Form_U_Shell_nabs_pow__463757226d79
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:52:20.002042+00:00
-- url     : https://prove2.me/theorems/2b67269e-f398-5c40-b3f7-897d6261839d
-- title:
--   P2 M Positivity Theory Rg Ud Form U Shell nabs pow  463757226d79: P2 M Positivity Theory Rg Ud Form U Shell nabs pow  463757226d79
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Shell nabs pow  463757226d79 construction uses the P2 M Positivity Theory Rg Ud Form U Shell nabs pow  463757226d79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/ContinuousColElVal.lean#L195-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/ContinuousColElVal.lean#L195-L195

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_c6.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_RgUd_Form_U_Shell_nabs_pow__463757226d79 (z : kˣ) (n : ℕ) : nabs k (z ^ n) = nabs k z ^ n := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Shell».«nabs_pow'» := P2M_PositivityTheory_RgUd_Form_U_Shell_nabs_pow__463757226d79
