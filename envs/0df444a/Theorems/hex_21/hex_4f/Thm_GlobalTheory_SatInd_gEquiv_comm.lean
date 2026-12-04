-- Prove2me | Theorems.hex_21.hex_4f.Thm_GlobalTheory_SatInd_gEquiv_comm
-- name    : GlobalTheory.SatInd.gEquiv_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:26:41.710485+00:00
-- url     : https://prove2.me/theorems/214f0fd5-7d4e-508f-969c-bc000d8d8ad6
-- title:
--   Sat Ind: g Equiv comm
-- statement:
--   The Sat Ind construction uses the g Equiv comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GEquivIntL.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GEquivIntL.lean#L49-L53

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.AUTREP Formalism.UG ReciprocityTheory.Aut
open GlobalTheory GlobalTheory.SatInd
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))} {w : HeightOneSpectrum (𝓞 L)}

theorem GlobalTheory.SatInd.gEquiv_comm (D D' : InertDatum L n v w) :
    ∀ x, gEquiv D D' (D.σw x) = D'.σw (gEquiv D D' x) := by sorry
