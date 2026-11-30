-- Prove2me | Theorems.hex_41.hex_48.Thm_GlobalTheory_CapAdInv_qdet_ad
-- name    : GlobalTheory.CapAdInv.qdet_ad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:07:11.314046+00:00
-- url     : https://prove2.me/theorems/41488cf2-4c27-529b-8d80-b1e46c54c471
-- title:
--   Cap Ad Inv: qdet ad
-- statement:
--   The Cap Ad Inv construction uses the qdet ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CapCommuteRtInfGL.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CapCommuteRtInfGL.lean#L13-L22

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_bf.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QminorSwapAdjacent
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Formalism.REAL
open GlobalTheory GlobalTheory.CapAdInv
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CapAdInv.qdet_ad {n : ℕ} (E : Fin n → Fin n → A) (hE : GlRel E) (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hQP : Q * P = 1) (u : ℂ) :
    qdet (fun a b => ∑ c, ∑ d, (P c a * Q b d) • E c d) u = qdet E u := by sorry
