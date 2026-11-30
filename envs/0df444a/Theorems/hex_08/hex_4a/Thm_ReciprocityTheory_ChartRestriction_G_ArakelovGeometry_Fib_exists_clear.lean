-- Prove2me | Theorems.hex_08.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_exists_clear
-- name    : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.exists_clear
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:59:05.129443+00:00
-- url     : https://prove2.me/theorems/084a9a86-7b84-4e74-9119-3b924c167985
-- title:
--   Fib: exists clear
-- statement:
--   The Fib construction uses the exists clear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/FibreStC.lean#L323-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/FibreStC.lean#L323-L335

import Definitions.hex_df.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_FibreStB
import Definitions.hex_fa.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_FibreStC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib
open Polynomial IntermediateField

theorem ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.exists_clear {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] {ι : Type*} [Fintype ι] (q : ι → K[X]) :
    ∃ (b : A) (Q : ι → A[X]), b ≠ 0 ∧
      ∀ i, (Q i).map (algebraMap A K) = C (algebraMap A K b) * q i := by sorry
