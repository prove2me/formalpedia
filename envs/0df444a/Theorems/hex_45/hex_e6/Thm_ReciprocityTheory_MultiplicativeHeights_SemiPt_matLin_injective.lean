-- Prove2me | Theorems.hex_45.hex_e6.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_matLin_injective
-- name    : ReciprocityTheory.MultiplicativeHeights.SemiPt.matLin_injective
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:12:49.116483+00:00
-- url     : https://prove2.me/theorems/45e6c9f8-3fa9-4b1b-86e2-28811246a07e
-- title:
--   Semi Pt: mat Lin injective
-- statement:
--   The Semi Pt construction uses the mat Lin injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegT.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegT.lean#L17-L22

import Definitions.hex_f0.hex_ee.Def_ReciprocityTheory_SemistableReduction_SemiDegG
import Definitions.hex_ba.hex_4a.Def_ReciprocityTheory_SemistableReduction_SemiDegT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.SemiPt
open Matrix NumberField ComplexConjugate
open scoped ComplexOrder

theorem ReciprocityTheory.MultiplicativeHeights.SemiPt.matLin_injective {K : Type} [Field K] [NumberField K] {r : ℕ}
    (Q : Matrix (Fin r) (Fin r) K) (hQ : Q.det ≠ 0) : Function.Injective (matLin Q) := by sorry
