-- Prove2me | solution 1 for Formalism.IndefR.Fin.PDB.exists_nat_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:31:36.297138+00:00
-- url     : https://prove2.me/submissions/745f645f-467d-4d87-8366-9b306f04f31f

import Definitions.hex_b4.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualBSt
import Definitions.hex_d5.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherLast
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Theorems.hex_da.hex_7a.Thm_UpperTheory_Reformulated_B_Rd4_exists_nat_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.PDB
theorem _root_.solution {n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
    (hΛ : Submodule.IsLattice D.host.E Λ) (x : Fin n → D.host.E) :
    ∃ N : ℕ, 0 < N ∧ (N : D.host.E) • x ∈ Λ :=
  _root_.UpperTheory.Reformulated.B.Rd4.exists_nat_smul_mem hΛ x
end Formalism.IndefR.Fin.PDB
