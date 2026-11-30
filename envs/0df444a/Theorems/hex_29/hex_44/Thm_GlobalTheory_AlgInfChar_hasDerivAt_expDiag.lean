-- Prove2me | Theorems.hex_29.hex_44.Thm_GlobalTheory_AlgInfChar_hasDerivAt_expDiag
-- name    : GlobalTheory.AlgInfChar.hasDerivAt_expDiag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:05:50.943459+00:00
-- url     : https://prove2.me/theorems/29446da8-1494-5589-9f9f-7e3d265c719c
-- title:
--   Alg Inf Char: has Deriv At exp Diag
-- statement:
--   The Alg Inf Char construction uses the has Deriv At exp Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L271-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L271-L277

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

theorem GlobalTheory.AlgInfChar.hasDerivAt_expDiag (δ : Fin a → Cinf E) :
    HasDerivAt (fun t : ℝ => toL (expDiag (t • δ)).val) (toL (diagonal δ)) 0 := by sorry
