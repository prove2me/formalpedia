-- Prove2me | Theorems.hex_39.hex_6b.Thm_UpperTheory_Ru_crystallineComparison_Th_chain_ext
-- name    : UpperTheory.Ru.crystallineComparison.Th.chain_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:44:19.574759+00:00
-- url     : https://prove2.me/theorems/396b2e55-f110-547c-94f7-14697aa553a2
-- title:
--   Th: chain ext
-- statement:
--   The Th construction uses the chain ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/FaceSnocCastSucc.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/FaceSnocCastSucc.lean#L82-L84

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_83.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceSnocCastSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory
open GlobalTheory.CatH (face toLast)
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.Th
variable {E : Type*} [Category E]

theorem UpperTheory.Ru.crystallineComparison.Th.chain_ext {n : ℕ} {T T' : ComposableArrows E n} (ho : ∀ i, T.obj i = T'.obj i)
    (hm : ∀ i j (h : i ≤ j), T.map (homOfLE h) = eqToHom (ho i) ≫ T'.map (homOfLE h) ≫ eqToHom (ho j).symm) : T = T' := by sorry
