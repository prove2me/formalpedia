-- Prove2me | Theorems.hex_0b.hex_44.Thm_UpperTheory_Ru_crystallineComparison_Th_cOf_tOf
-- name    : UpperTheory.Ru.crystallineComparison.Th.cOf_tOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:30.274082+00:00
-- url     : https://prove2.me/theorems/0b445058-db87-5d46-a98b-837847c5797d
-- title:
--   Th: c Of t Of
-- statement:
--   The Th construction uses the c Of t Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/VanishOfExact.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/VanishOfExact.lean#L64-L68

import Definitions.hex_14.hex_32.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TPullTMap
import Definitions.hex_e5.hex_2f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VanishOfExact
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
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
open GlobalTheory.CatH (face toLast)
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.Th
variable {C : Type 1} [Category.{0} C]
variable (P : C ⥤ Type)
variable {P}

theorem UpperTheory.Ru.crystallineComparison.Th.cOf_tOf {K : Coef C} {k : ℕ} (f : Cn (elF P (zm K)) k) : cOf (tOf f) = f := by sorry
