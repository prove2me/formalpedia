-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.thC_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:01:17.144454+00:00
-- url     : https://prove2.me/submissions/7c2e5df5-cba1-4b56-8c1b-8941c43a0d9c

import Mathlib
import Definitions.hex_8f.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_CellVecFixed
import Definitions.hex_48.hex_16.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenCpt
import Definitions.hex_e6.hex_94.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenLin
import Definitions.hex_c0.hex_f0.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenFun
import Theorems.hex_06.hex_ff.Thm_DiscreteGroups_sglob_DzType_blk_eOne
import Theorems.hex_92.hex_70.Thm_DiscreteGroups_sglob_DzType_eOne_mk
import Theorems.hex_01.hex_a7.Thm_DiscreteGroups_sglob_DzType_superDiag_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] DiscreteGroups.sglob.DzType.blk_eOne
attribute [local simp] DiscreteGroups.sglob.DzType.eOne_mk



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (ψ : AddChar k Circle) {a b : GL (Fin m) k} (ha : a ∈ unipB k (Fin m)) (hb : b ∈ unipB k (Fin m)) :
    thC ψ (a * b) = thC ψ a * thC ψ b := by
  simp [thC, superDiag_mul ha hb, AddChar.map_add_eq_mul]
end DiscreteGroups.sglob.DzType
