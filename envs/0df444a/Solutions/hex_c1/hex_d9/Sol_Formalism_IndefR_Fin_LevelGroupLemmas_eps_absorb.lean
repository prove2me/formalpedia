-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.eps_absorb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:44:47.276251+00:00
-- url     : https://prove2.me/submissions/22f5e069-d017-45b7-961b-98c4e7f44c45

import Definitions.hex_23.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SbHalfHalfInd
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Definitions.hex_d4.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSum
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Definitions.hex_d8.hex_14.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AlgebraMapAEEqZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_44.hex_fa.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_idemSum_below_inj
import Theorems.hex_60.hex_57.Thm_Formalism_IndefR_Fin_below_of_idemAt
import Theorems.hex_f0.hex_32.Thm_Formalism_IndefR_Fin_phiE_mul
import Theorems.hex_90.hex_9d.Thm_Formalism_IndefR_Fin_phiE_orth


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
theorem _root_.solution {P : Finset (Formalism.L2.DIV.Pl D.host.E)} {e : AE D} {es : Formalism.L2.DIV.Pl D.host.E → AE D}
    (hes : ∀ PP ∈ P, Formalism.L2.NTheta.IsIdemAt (es PP) PP) (he : e = ∑ PP ∈ P, es PP) (hc : e * cA D e = 0)
    {PP : Formalism.L2.DIV.Pl D.host.E} (hPP : PP ∈ P) :
    algebraMap (AF D.host.F) (AE D) (sA (belowPl PP) 1) * (e + cA D e) =
      algebraMap (AF D.host.F) (AE D) (sA (belowPl PP) 1) := by
  have hsum : e + cA D e = ∑ Q ∈ P, phiE (D := D) (belowPl Q) 1 := by
    rw [he, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun Q hQ => below_of_idemAt (hes Q hQ)
  change phiE (D := D) (belowPl PP) 1 * (e + cA D e) = phiE (D := D) (belowPl PP) 1
  rw [hsum, Finset.mul_sum, Finset.sum_eq_single_of_mem PP hPP]
  · rw [← phiE_mul, one_mul]
  · intro Q hQ hne
    exact phiE_orth fun h => hne (idemSum_below_inj hes he hc hPP hQ h).symm
end Formalism.IndefR.Fin.LevelGroupLemmas
