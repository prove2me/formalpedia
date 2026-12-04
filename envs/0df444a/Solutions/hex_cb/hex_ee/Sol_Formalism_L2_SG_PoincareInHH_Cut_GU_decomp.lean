-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:51:13.710334+00:00
-- url     : https://prove2.me/submissions/17cd96af-a2a7-4082-a248-4e84bba31c31

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_ac.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuCore
import Theorems.hex_16.hex_bd.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_zs_mL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Level
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution (hP : ProjModG X) {v : VA X.B.I} (hv : v ∈ X.B.I.Lf)
    (ho : (∀ a, ZMod' X.B.I X.B.g (hA X.B.I (X.e0 a) v) ∧ ZMod' X.B.I X.B.g (hA X.B.I (X.f0 a) v)) ∧
      ZMod' X.B.I X.B.g (hA X.B.I X.z0 v)) :
    v - ∑ i, hA X.B.I (X.bwd i) v • X.bw i - ∑ i, hA X.B.I (X.bw i) v • X.bwd i ∈ mL X.B.I X.B.g := by
  have hA' : ∑ a, hA X.B.I (X.f0 a) v • X.e0 a ∈ mL X.B.I X.B.g :=
    Submodule.sum_mem _ fun a _ => zs_mL X (ho.1 a).2 (X.vectorsInLattice.1 a).1
  have hB' : ∑ a, hA X.B.I (X.e0 a) v • X.f0 a ∈ mL X.B.I X.B.g :=
    Submodule.sum_mem _ fun a _ => zs_mL X (ho.1 a).1 (X.vectorsInLattice.1 a).2
  have hC' : hA X.B.I X.z0 v • X.z0 ∈ mL X.B.I X.B.g := zs_mL X ho.2 X.vectorsInLattice.2.1
  have he : v - ∑ i, hA X.B.I (X.bwd i) v • X.bw i - ∑ i, hA X.B.I (X.bw i) v • X.bwd i =
      piG X v + ∑ a, hA X.B.I (X.f0 a) v • X.e0 a + ∑ a, hA X.B.I (X.e0 a) v • X.f0 a -
        hA X.B.I X.z0 v • X.z0 := by
    unfold piG; abel
  rw [he]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (hP v hv) hA') hB') hC'
end Formalism.L2.SG.PoincareInHH.Cut.GU
