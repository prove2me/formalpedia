-- Prove2me | Theorems.hex_2a.hex_17.Thm_GlobalTheory_AlgInfChar_qdet_commute_dualE
-- name    : GlobalTheory.AlgInfChar.qdet_commute_dualE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:05:26.998768+00:00
-- url     : https://prove2.me/theorems/2a176141-44d6-539f-a117-32f84c74d579
-- title:
--   Alg Inf Char: qdet commute dual E
-- statement:
--   The Alg Inf Char construction uses the qdet commute dual E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L502-L512
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L502-L512

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem GlobalTheory.AlgInfChar.qdet_commute_dualE (Ξ : AlgRep E a) (τ τ' : E →+* ℂ) (u : ℂ) (i j : Fin a) :
    Commute (Formalism.REAL.qdet (dualE Ξ τ) u) (dualE Ξ τ' i j) := by sorry
