-- Prove2me | Theorems.hex_1b.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_AR_kaehlerD_aeval_eq_sum
-- name    : ReciprocityTheory.ChartRestriction.G.AR.kaehlerD_aeval_eq_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:58:13.788146+00:00
-- url     : https://prove2.me/theorems/1bb88607-edbd-5afe-81f1-238ee87ba3db
-- title:
--   AR: kaehler D aeval eq sum
-- statement:
--   The AR construction uses the kaehler D aeval eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/TrdegPf.lean#L6-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/TrdegPf.lean#L6-L26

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

theorem ReciprocityTheory.ChartRestriction.G.AR.kaehlerD_aeval_eq_sum {K : Type*} {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {D : ℕ}
    (x : Fin D → Ω) (P : MvPolynomial (Fin D) K) :
    KaehlerDifferential.D K Ω (aeval x P) =
      ∑ i, aeval x (pderiv i P) • KaehlerDifferential.D K Ω (x i) := by sorry
