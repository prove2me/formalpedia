-- Prove2me | Theorems.hex_47.hex_b5.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_degAt_segRen_off
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.mem_degAt_segRen_off
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:44:27.180954+00:00
-- url     : https://prove2.me/theorems/47b59e7b-b683-5da9-8998-00fc09af933a
-- title:
--   Pf: mem deg At seg Ren off
-- statement:
--   The Pf construction uses the mem deg At seg Ren off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialDegreeAtW.lean#L97-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialDegreeAtW.lean#L97-L104

import Definitions.hex_ec.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported
import Definitions.hex_65.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialDegreeAtW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}

theorem Formalism.MainNotions.SelectionLemmas.Pf.mem_degAt_segRen_off {R : Type} [CommRing R] (j : ℤ) {n : ℕ} (A : MvPolynomial (Fin (segN X.F j) × Fin n) R)
    (x : ℤ) (hx : x ∉ X.F.letters j) : DegAt x 0 (segRen X.F j R n A) := by sorry
