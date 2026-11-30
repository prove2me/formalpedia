-- Prove2me | solution 1 for GlobalTheory.CuspCoef.fix_mem_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:37:44.368578+00:00
-- url     : https://prove2.me/submissions/52a74474-544f-477b-86dd-bd56f394edee

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspCoef
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CuspCoef
theorem _root_.solution {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (l : Module.Dual ℂ V) (hl : IsOpen {g | π.dual g l = l}) :
    {g : GL (Fin N) k | ∀ y, l (π g y) = l y} ∈ 𝓝 (1 : GL (Fin N) k) := by
  have ho : IsOpen ((fun g : GL (Fin N) k => g⁻¹) ⁻¹' {g | π.dual g l = l}) :=
    hl.preimage continuous_inv
  refine Filter.mem_of_superset (ho.mem_nhds (by
    simp only [Set.mem_preimage, inv_one, Set.mem_setOf_eq, map_one, Module.End.one_apply])) fun g hg y => ?_
  have := LinearMap.congr_fun (show π.dual g⁻¹ l = l from hg) y
  simpa [Representation.dual_apply, Module.Dual.transpose_apply] using this
end GlobalTheory.CuspCoef
