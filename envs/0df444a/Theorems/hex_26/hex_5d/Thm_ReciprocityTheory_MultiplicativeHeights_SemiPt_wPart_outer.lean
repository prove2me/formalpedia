-- Prove2me | Theorems.hex_26.hex_5d.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_wPart_outer
-- name    : ReciprocityTheory.MultiplicativeHeights.SemiPt.wPart_outer
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:57:42.701176+00:00
-- url     : https://prove2.me/theorems/265da3b2-5f5b-42bf-ad28-48f6ed2ea662
-- title:
--   Semi Pt: w Part outer
-- statement:
--   The Semi Pt construction uses the w Part outer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegF.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegF.lean#L23-L26

import Definitions.hex_f8.hex_a5.Def_ReciprocityTheory_SemistableReduction_SemiDegE
import Definitions.hex_bf.hex_42.Def_ReciprocityTheory_SemistableReduction_SemiDegF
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

theorem ReciprocityTheory.MultiplicativeHeights.SemiPt.wPart_outer (r m : ℕ) (i : Fin r) (h : (i : ℕ) < m ∨ r ≤ (i : ℕ) + m) :
    wPart r m i = Fin.rev i := by sorry
