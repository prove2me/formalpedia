-- Prove2me | solution 1 for ReciprocityTheory.Cheb.ucoord_prod_fundSystem_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:19:13.770774+00:00
-- url     : https://prove2.me/submissions/a8f9b31d-41b1-4c75-b8a2-651c7f163cf3

import Definitions.hex_00.hex_1b.Def_ReciprocityTheory_Chebotarev_Ucoord
import Definitions.hex_12.hex_d8.Def_ReciprocityTheory_Chebotarev_UnitPart
import Theorems.hex_bf.hex_94.Thm_ReciprocityTheory_Cheb_logEmbedding_prod_fundSystem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped Classical
open ReciprocityTheory ReciprocityTheory.Cheb
variable {E : Type} [Field E] [NumberField E]
namespace ReciprocityTheory.Cheb
theorem _root_.solution (f : Fin (rank E) → ℤ) (x : mixedSpace E)
    (hx : mixedEmbedding.norm x ≠ 0) (i : Fin (rank E)) :
    ucoord ((∏ i, (fundSystem E i) ^ (f i)) • x) i = ucoord x i + f i := by
  unfold ucoord
  rw [logMap_unit_smul _ hx, logEmbedding_prod_fundSystem, map_add]
  have : ∀ j, ((basisUnitLattice E j : unitLattice E) : logSpace E) =
      (basisUnitLattice E).ofZLatticeBasis ℝ (unitLattice E) j := fun j =>
    (Module.Basis.ofZLatticeBasis_apply ℝ (unitLattice E) (basisUnitLattice E) j).symm
  simp_rw [this, map_sum, map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_apply, add_comm]
end ReciprocityTheory.Cheb
