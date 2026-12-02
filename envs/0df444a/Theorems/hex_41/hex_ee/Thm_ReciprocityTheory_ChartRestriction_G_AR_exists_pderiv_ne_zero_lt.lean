-- Prove2me | Theorems.hex_41.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_AR_exists_pderiv_ne_zero_lt
-- name    : ReciprocityTheory.ChartRestriction.G.AR.exists_pderiv_ne_zero_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:58:13.994303+00:00
-- url     : https://prove2.me/theorems/41ee6e00-5a12-5ff1-b200-63e402abdbe4
-- title:
--   AR: exists pderiv ne zero lt
-- statement:
--   The AR construction uses the exists pderiv ne zero lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/TrdegPf.lean#L29-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/TrdegPf.lean#L29-L90

import Definitions.hex_b5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_DiffIndepStatement
import Definitions.hex_5a.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_TrdegPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR
open MvPolynomial

theorem ReciprocityTheory.ChartRestriction.G.AR.exists_pderiv_ne_zero_lt {K : Type*} [Field K] [CharZero K] {D : ℕ}
    (P : MvPolynomial (Fin D) K) (hP : 0 < P.totalDegree) :
    ∃ i, pderiv i P ≠ 0 ∧ (pderiv i P).totalDegree < P.totalDegree := by sorry
