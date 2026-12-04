-- Prove2me | solution 1 for Formalism.IndefR.Fin.latO_map_splitIdem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:59:06.282367+00:00
-- url     : https://prove2.me/submissions/2473bd84-cf42-41c9-bfe4-ad1c57a60e3a

import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_0e.hex_80.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplit
import Definitions.hex_2c.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitInt
import Theorems.hex_bd.hex_43.Thm_Formalism_IndefR_Fin_splitIdem_int
import Theorems.hex_88.hex_3f.Thm_Formalism_IndefR_Fin_latO_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
variable {D : D7}
namespace Formalism.IndefR.Fin
theorem _root_.solution (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
    (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) {e : AE D} (he : IsSplitIdem D e) {u : WO S T}
    (hu : u ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True)) :
    u.map (fun a => e * a) ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E))
      (fun _ => True) := by
  have : u.map (fun a => e * a) = e • u := by ext i j; rfl
  rw [this]
  exact latO_smul_mem S T ΛS ΛT (splitIdem_int he) hu
end Formalism.IndefR.Fin
