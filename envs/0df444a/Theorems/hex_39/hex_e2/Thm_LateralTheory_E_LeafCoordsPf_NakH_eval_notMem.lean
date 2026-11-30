-- Prove2me | Theorems.hex_39.hex_e2.Thm_LateralTheory_E_LeafCoordsPf_NakH_eval_notMem
-- name    : LateralTheory.E.LeafCoordsPf.NakH.eval_notMem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:39.460132+00:00
-- url     : https://prove2.me/theorems/39e2976e-8350-5ecf-9f7e-52c9a3c40e28
-- title:
--   Nak H: eval not Mem
-- statement:
--   The Nak H construction uses the eval not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPfNakH.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPfNakH.lean#L10-L23

import Definitions.hex_a0.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPf
import Definitions.hex_ee.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPfNakH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPf.NakH
open scoped Pointwise
open Polynomial

theorem LateralTheory.E.LeafCoordsPf.NakH.eval_notMem {B : Type} [CommRing B] {P : Ideal B} (hP : P.IsPrime) (p : B[X]) (hm : p.Monic)
    (hc : ∀ k, p.coeff k ∈ P ^ (p.natDegree - k)) {h : B} (hh : h ∉ P) : p.eval h ∉ P := by sorry
