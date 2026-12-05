-- Prove2me | Theorems.hex_31.hex_11.Thm_P2M_GlobalTheory_Hk3_GramConv_hform_add_right__976fcda1f860
-- name    : P2M_GlobalTheory_Hk3_GramConv_hform_add_right__976fcda1f860
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:04.163298+00:00
-- url     : https://prove2.me/theorems/3111c609-1152-59bd-8102-54e03a698a37
-- title:
--   P2 M Global Theory Hk3 Gram Conv hform add right  976fcda1f860: P2 M Global Theory Hk3 Gram Conv hform add right  976fcda1f860
-- statement:
--   The P2 M Global Theory Hk3 Gram Conv hform add right  976fcda1f860 construction uses the P2 M Global Theory Hk3 Gram Conv hform add right  976fcda1f860 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GramClassEqOfSigmaHermitianFormBounds.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GramClassEqOfSigmaHermitianFormBounds.lean#L17-L19

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_5b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GramClassEqOfSigmaHermitianFormBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.GramConv
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem P2M_GlobalTheory_Hk3_GramConv_hform_add_right__976fcda1f860 (σ : L →+* L) {n : ℕ} (J : Matrix (Fin n) (Fin n) L) (u w w' : Fin n → L) :
    Formalism.UG.hform σ J u (w + w') = Formalism.UG.hform σ J u w + Formalism.UG.hform σ J u w' := by sorry

alias «GlobalTheory».«Hk3».«GramConv».«hform_add_right'» := P2M_GlobalTheory_Hk3_GramConv_hform_add_right__976fcda1f860
