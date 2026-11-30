-- Prove2me | Theorems.hex_0f.hex_95.Thm_UpperTheory_V_W_groupDeterminant_existsUnique_descent_of_injective
-- name    : UpperTheory.V.W.groupDeterminant_existsUnique_descent_of_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:19:33.806132+00:00
-- url     : https://prove2.me/theorems/0f952ee6-a77f-538a-85fc-9b3895d79b3d
-- title:
--   W: group Determinant exists Unique descent of injective
-- statement:
--   The W construction uses the group Determinant exists Unique descent of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeilGroupCharacters/GroupDeterminantExistsUniqueDescentOfInjective.lean#L62-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeilGroupCharacters/GroupDeterminantExistsUniqueDescentOfInjective.lean#L62-L127

import Definitions.hex_34.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_Inertia
import Definitions.hex_ac.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DCoefMem
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_2d.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DPoly
import Definitions.hex_10.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDet
import Definitions.hex_ce.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_GroupDeterminantExistsUniqueDescentOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W

theorem UpperTheory.V.W.groupDeterminant_existsUnique_descent_of_injective :
    ∀ (n : ℕ) (A' A G : Type) [CommRing A'] [CommRing A] [Group G] (f : A' →+* A), Function.Injective f → ∀ D : GDet n A G, (∀ i g, D.lam i (MonoidAlgebra.single g 1) ∈ f.range) → ∃! D' : GDet n A' G, D'.map f = D := by sorry
