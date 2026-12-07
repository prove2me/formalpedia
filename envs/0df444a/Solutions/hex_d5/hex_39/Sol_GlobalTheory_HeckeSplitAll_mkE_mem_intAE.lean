-- Prove2me | solution 1 for GlobalTheory.HeckeSplitAll.mkE_mem_intAE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:19:01.280433+00:00
-- url     : https://prove2.me/submissions/4e7d102c-6568-4765-8e97-c8f8af04115d

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetNormOne
import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_25.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitChar
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Theorems.hex_02.hex_74.Thm_GlobalTheory_HeckeSplitAll_Approx_norm_le_one_iff_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeSplitAll
variable {D : D7}
namespace GlobalTheory.HeckeSplitAll
theorem _root_.solution (δ : 𝓞 D.host.E) (a b : Af D.host.F) (ha : ∀ v, ‖a v‖ ≤ 1) (hb : ∀ v, ‖b v‖ ≤ 1) :
    mkE (F := D.host.F) (δ : D.host.E) (Af D.host.F) a b ∈ intAE D :=
  add_mem (AddSubgroup.subset_closure ⟨a, fun v => (norm_le_one_iff_int v _).1 (ha v), 1, rfl⟩)
    (AddSubgroup.subset_closure ⟨b, fun v => (norm_le_one_iff_int v _).1 (hb v), δ, rfl⟩)
end GlobalTheory.HeckeSplitAll
