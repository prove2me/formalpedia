-- Prove2me | Theorems.hex_32.hex_43.Thm_GlobalTheory_LKMid_twistedNormProductIterate_map_intertwining
-- name    : GlobalTheory.LKMid.twistedNormProductIterate_map_intertwining
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:52:26.531073+00:00
-- url     : https://prove2.me/theorems/3243d9dd-9c8e-58d4-8ef5-3d02d47787dd
-- title:
--   LKMid: twisted Norm Product Iterate map intertwining
-- statement:
--   The LKMid construction uses the twisted Norm Product Iterate map intertwining property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjOfTwistedNormEqGLOneUnramified.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjOfTwistedNormEqGLOneUnramified.lean#L9-L16

import Mathlib
import Definitions.hex_eb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
import Definitions.hex_1f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Hilbert90TensorPadicUnramifiedExtension
import Definitions.hex_0a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjOfTwistedNormEqGLOneUnramified
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKMid

theorem GlobalTheory.LKMid.twistedNormProductIterate_map_intertwining {H H' : Type} [Group H] [Group H'] (θ : H →* H) (θ' : H' →* H') (f : H →* H')
    (hf : ∀ x, f (θ x) = θ' (f x)) (r : ℕ) (x : H) : f (nrmG θ r x) = nrmG θ' r (f x) := by sorry
