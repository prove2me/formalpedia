-- Prove2me | Theorems.hex_0f.hex_94.Thm_UpperTheory_Ru_crystallineComparison_Th_d_cOf
-- name    : UpperTheory.Ru.crystallineComparison.Th.d_cOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:29.459647+00:00
-- url     : https://prove2.me/theorems/0f947f51-ae5b-57b0-91e5-0c84ff7647fa
-- title:
--   Th: d c Of
-- statement:
--   The Th construction uses the d c Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/VanishOfExact.lean#L86-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/VanishOfExact.lean#L86-L93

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

theorem UpperTheory.Ru.crystallineComparison.Th.d_cOf {K : Coef C} {k : ℕ} (u : L P k ⟶ K) : d (elF P (zm K)) k (cOf u) = cOf (dL P k ≫ u) := by sorry
