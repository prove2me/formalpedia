-- Prove2me | solution 1 for LateralTheory.DivDb.MatrixUnitConstruction.rel_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:58:13.97986+00:00
-- url     : https://prove2.me/submissions/7d88215c-ec6d-4f67-b97c-394be8da0c60

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_25.hex_40.Def_Development_EtaleCohomology_DivisorCycles_MatUnitsOf
import Theorems.hex_90.hex_59.Thm_LateralTheory_DivDb_MatrixUnitConstruction_pr_symm
import Theorems.hex_f2.hex_60.Thm_LateralTheory_DivDb_MatrixUnitConstruction_pr_refl
import Theorems.hex_0d.hex_f9.Thm_LateralTheory_DivDb_MatrixUnitConstruction_pr_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.MatrixUnitConstruction
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {A : Subalgebra C (Mat C N)} {p : Fin n → Mat C N}
namespace LateralTheory.DivDb.MatrixUnitConstruction
theorem _root_.solution (hp : Sys p) (hc : Corner A p) : Equivalence (rel A p) where
  refl i := ⟨_, _, pr_refl hp hc i⟩
  symm := fun ⟨_, _, h⟩ => ⟨_, _, pr_symm h⟩
  trans := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, pr_trans hp h h'⟩
end LateralTheory.DivDb.MatrixUnitConstruction
