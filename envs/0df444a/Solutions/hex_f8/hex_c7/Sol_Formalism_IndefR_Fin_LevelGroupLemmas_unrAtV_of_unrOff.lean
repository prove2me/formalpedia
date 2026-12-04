-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.unrAtV_of_unrOff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:37:55.961768+00:00
-- url     : https://prove2.me/submissions/4626dd03-040f-4efd-8dba-8c051c2780cb

import Definitions.hex_23.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SbHalfHalfInd
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Definitions.hex_d4.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSum
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Definitions.hex_d8.hex_14.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AlgebraMapAEEqZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)}
    (hv : (e + cA D e) * algebraMap (AF D.host.F) (AE D) (sA v 1) = 0) {χ : (AE D)ˣ →* Circle} (hU : UnrOff e χ) :
    WeilFull.UnrAtV (sA v 1) χ := by
  intro x hx hf hfi
  set a := algebraMap (AF D.host.F) (AE D) (sA v 1) with ha
  have hx' : (x : AE D) - 1 = a * ((x : AE D) - 1) := by linear_combination hx
  have hinf : infPart D a = 0 := by
    have h0 : fstA D.host.F (sA v (1 : v.adicCompletion D.host.F)) = 0 := rfl
    rw [ha]
    show (Algebra.TensorProduct.map (fstA D.host.F) (AlgHom.id D.host.F D.host.E))
      (sA v (1 : v.adicCompletion D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E)) = 0
    rw [Algebra.TensorProduct.map_tmul, h0, TensorProduct.zero_tmul]
  have hinfx : infPart D (x : AE D) = 1 := by
    have h1 := congrArg (infPart D) hx'
    rw [map_sub, map_mul, hinf, zero_mul, map_one, sub_eq_zero] at h1
    exact h1
  have hex : (e + cA D e) * (x : AE D) = e + cA D e := by
    have h2 : (e + cA D e) * ((x : AE D) - 1) = 0 := by rw [hx', ← mul_assoc, hv, zero_mul]
    linear_combination h2
  exact hU x hinfx hf hfi hex
end Formalism.IndefR.Fin.LevelGroupLemmas
