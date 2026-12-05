-- Prove2me | solution 1 for Formalism.IndefR.Fin.lsdE_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:23:52.652954+00:00
-- url     : https://prove2.me/submissions/25fdab44-9793-4781-872e-7583665c6017

import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_13.hex_a0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExApp
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_5a.hex_bf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LatticeVariant
import Definitions.hex_9e.hex_ad.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSDa
import Theorems.hex_e4.hex_e3.Thm_Formalism_IndefR_Fin_VacEx_nsmul_pairA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
theorem solution (N : ℕ) (i : Fin T.rank) (j : Fin S.rank) (β : Af D.host.F) (e : D.host.E) :
    N • lsdE S T i j β e = lsdE S T i j (algebraMap D.host.F (Af D.host.F) (N : D.host.F) * β) e := by
  have key : ∀ x : AF D.host.F, N • (x ⊗ₜ[D.host.F] e) = (N • x) ⊗ₜ[D.host.F] e := by
    intro x
    induction N with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ih, succ_nsmul, TensorProduct.add_tmul]
  ext i' j'
  simp only [lsdE, Matrix.smul_apply, Matrix.of_apply]
  split_ifs
  · rw [key, VacEx.nsmul_pairA, nsmul_eq_mul, ← map_natCast (algebraMap D.host.F (Af D.host.F))]
  · rw [smul_zero]
