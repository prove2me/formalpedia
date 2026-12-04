-- Prove2me | Theorems.hex_3f.hex_14.Thm_GlobalTheory_GammaAct_wittEquiv_teich
-- name    : GlobalTheory.GammaAct.wittEquiv_teich
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:47:57.058162+00:00
-- url     : https://prove2.me/theorems/3f1414c7-e4da-58ef-a429-be03721f7746
-- title:
--   Gamma Act: witt Equiv teich
-- statement:
--   The Gamma Act construction uses the witt Equiv teich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTiltAutomorphismTransport.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTiltAutomorphismTransport.lean#L42-L44

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_68.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLiftOfRingAutomorphismStatement
import Definitions.hex_a4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTiltAutomorphismTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GammaAct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

theorem GlobalTheory.GammaAct.wittEquiv_teich (G : PreTilt O p ≃+* PreTilt O p) (x : PreTilt O p) :
    wittEquiv G (WittVector.teichmuller p x) = WittVector.teichmuller p (G x) := by sorry
