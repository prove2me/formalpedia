-- Prove2me | Theorems.hex_3d.hex_f9.Thm_GlobalTheory_TwoBasesDet_valuation_div_le_one
-- name    : GlobalTheory.TwoBasesDet.valuation_div_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:56:23.342206+00:00
-- url     : https://prove2.me/theorems/3df982cf-9534-5a91-be72-6a58fb8f5a8f
-- title:
--   Two Bases Det: valuation div le one
-- statement:
--   The Two Bases Det construction uses the valuation div le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetValuationsSumZeroSameLocalLattice.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetValuationsSumZeroSameLocalLattice.lean#L35-L42

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetValuationsSumZeroSameLocalLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj
open GlobalTheory GlobalTheory.TwoBasesDet

theorem GlobalTheory.TwoBasesDet.valuation_div_le_one {K : Type} [Field K] [NumberField K] (𝔓 : HeightOneSpectrum (𝓞 K))
    (c d : 𝓞 K) (hd : d ∉ 𝔓.asIdeal) : 𝔓.valuation K ((c : K) / d) ≤ 1 := by sorry
