-- Prove2me | Theorems.hex_36.hex_73.Thm_GlobalTheory_CuspRep_UnipInv_Eop_unip_left
-- name    : GlobalTheory.CuspRep.UnipInv.Eop_unip_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:38:52.923839+00:00
-- url     : https://prove2.me/theorems/3673ceb1-8c14-5823-9360-3baf6b32ebf4
-- title:
--   Unip Inv: Eop unip left
-- statement:
--   The Unip Inv construction uses the Eop unip left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EopPreservesLeftUnipotentInvariance.lean#L7-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EopPreservesLeftUnipotentInvariance.lean#L7-L22

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_8c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EopPreservesLeftUnipotentInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.UnipInv

theorem GlobalTheory.CuspRep.UnipInv.Eop_unip_left :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a r : ℕ) (f : Sm E a),
      (∀ (x : BlockIx a r → Ad E) (g : GA E a), f.1 (unip x * g) = f.1 g) →
      ∀ (τ : E →+* ℂ) (i j : Fin a) (x : BlockIx a r → Ad E) (g : GA E a),
        (Eop τ i j f).1 (unip x * g) = (Eop τ i j f).1 g := by sorry
