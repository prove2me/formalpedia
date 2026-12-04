-- Prove2me | solution 1 for Formalism.IndefR.Fin.PDA.exists_nat_smul_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:25:07.479478+00:00
-- url     : https://prove2.me/submissions/fb1ceaaf-f934-4c64-bbf3-b92eefefcc70

import Definitions.hex_2f.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PairingRankOneMemInverseDifferent
import Definitions.hex_89.hex_b6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsNatSmulMem
import Definitions.hex_29.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsNatSmulSingle
import Theorems.hex_d8.hex_42.Thm_Formalism_IndefR_Fin_PDA_uniform_nat
import Theorems.hex_7d.hex_07.Thm_Formalism_IndefR_Fin_PDA_exists_nat_smul_mem
import Theorems.hex_a5.hex_c7.Thm_UpperTheory_Reformulated_B_ExistsNatSmulMem_exists_nat_smul_mem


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
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDA
open Formalism.IndefR.Fin Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.PDA
theorem _root_.solution {n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
    (hΛ : Submodule.IsLattice D.host.E Λ) :
    ∃ m : ℕ, 0 < m ∧ ∀ j, (m : D.host.E) • (Pi.single j 1 : Fin n → D.host.E) ∈ Λ := by
  refine uniform_nat (fun j m => (m : D.host.E) • (Pi.single j 1 : Fin n → D.host.E) ∈ Λ) (fun j k m h => ?_)
    (fun j => exists_nat_smul_mem hΛ _)
  rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul]
  exact Λ.nsmul_mem h m
end Formalism.IndefR.Fin.PDA
