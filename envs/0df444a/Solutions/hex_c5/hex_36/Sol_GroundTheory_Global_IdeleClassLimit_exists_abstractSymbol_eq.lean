-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.exists_abstractSymbol_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:28:45.490853+00:00
-- url     : https://prove2.me/submissions/e8e8f402-d598-4d8e-922b-18ae91034ca2

import Mathlib
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (c : IdeleClassGroup K.1) :
    ∃ g : K.1.fixingSubgroup, abstractSymbol K L c = Abelianization.of (restrictHom g) := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (abstractSymbol K L c)
  obtain ⟨g, rfl⟩ := restrictHom_surjective (F := K) (E := L) σ
  exact ⟨g, hσ.symm⟩
end GroundTheory.Global.IdeleClassLimit
