-- Prove2me | Theorems.hex_0e.hex_0c.Thm_GlobalTheory_LieONB_inG_iff
-- name    : GlobalTheory.LieONB.inG_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:17:26.976828+00:00
-- url     : https://prove2.me/theorems/0e0c66f1-e0e6-4645-ab9a-7fe3a6bc4924
-- title:
--   Lie ONB: in G iff
-- statement:
--   The Lie ONB construction uses the in G iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L35-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L35-L49

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.LieONB
variable {n : ℕ}

theorem GlobalTheory.LieONB.inG_iff (ε : Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℂ) :
    inG ε X ↔ ∀ a b, (X b a).re = -(sg ε a * sg ε b) * (X a b).re ∧
      (X b a).im = (sg ε a * sg ε b) * (X a b).im := by sorry
