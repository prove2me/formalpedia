-- Prove2me | Theorems.hex_32.hex_f4.Thm_GlobalTheory_Mem_Top_ev_preX_frame
-- name    : GlobalTheory.Mem.Top.ev_preX_frame
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:21:59.463162+00:00
-- url     : https://prove2.me/theorems/32f43c9b-b270-51b5-882c-cff33be521e8
-- title:
--   Top: ev pre X frame
-- statement:
--   The Top construction uses the ev pre X frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpreadLamOfLe.lean#L77-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpreadLamOfLe.lean#L77-L204

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_87.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WindowLower
import Definitions.hex_93.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHFrameDtPackPre
import Definitions.hex_9e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DsPPosAndLower
import Definitions.hex_9c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpreadLamOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions.Examples₂ GlobalTheory.EX.WinLow
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mem.Top.ev_preX_frame : StandardLattice.SiegelMassRatioCM → Ev fun K => ∀ B : Pre, K.Over B → Nonempty (PreX B) ∧ Nonempty (Fr B) := by sorry
