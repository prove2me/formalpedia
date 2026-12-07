-- Prove2me | Theorems.hex_20.hex_f4.Thm_GlobalTheory_ThKLocSS_socleOver_le
-- name    : GlobalTheory.ThKLocSS.socleOver_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:04.557627+00:00
-- url     : https://prove2.me/theorems/20f4f971-4fcf-5e68-b45b-0b5a04b10032
-- title:
--   Th KLoc SS: socle Over le
-- statement:
--   The Th KLoc SS construction uses the socle Over le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeSocleOverOfSimple.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeSocleOverOfSimple.lean#L24-L25

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThKLocSS
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.ThKLocSS.socleOver_le (T : Set (Module.End ℂ V)) {N D : Submodule ℂ V} (h : N ≤ D) : socleOver T N D ≤ D := by sorry
