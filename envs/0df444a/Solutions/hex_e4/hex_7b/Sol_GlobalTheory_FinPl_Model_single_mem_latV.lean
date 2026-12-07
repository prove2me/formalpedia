-- Prove2me | solution 1 for GlobalTheory.FinPl.Model.single_mem_latV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:11:09.750863+00:00
-- url     : https://prove2.me/submissions/be1b211f-a0dd-44d3-a692-8d0e9832d278

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Model
open GlobalTheory.AdelicU GlobalTheory.AdelicU.Supp
variable {D : D7}
attribute [local instance] GlobalTheory.FinPl.Model.relAt
attribute [local instance] GlobalTheory.FinPl.Model.locAt
namespace GlobalTheory.FinPl.Model
theorem _root_.solution (S : HSp D) (L : Lat S) (v : Pl D) (i : Fin S.rank)
    (hL : ∀ b : 𝓞 D.host.E, Pi.single i (b : D.host.E) ∈ L) :
    intAE D ≤ (latV S L (· = v)).comap ((AddMonoidHom.single (fun _ : Fin S.rank => AE D) i).comp
      ((singleTens D.host.E v).toAddMonoidHom.comp (GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.compFin D v).toAddMonoidHom)) := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨α, hα, b, rfl⟩
  refine AddSubgroup.subset_closure ⟨singleFin v (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV D.host.F v α), fun u => ?_,
    fun u hu => evalV_singleFin_ne hu _, 1, rfl, Pi.single i (b : D.host.E), hL b, funext fun j => ?_⟩
  · by_cases e : u = v
    · subst e; rw [evalV_singleFin_self]; exact hα u
    · rw [evalV_singleFin_ne e]; exact zero_mem _
  · change (Pi.single i (pairA D.host.F 0 (singleFin v (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV D.host.F v α)) ⊗ₜ[D.host.F] (b : D.host.E)) :
      Fin S.rank → AE D) j = _
    by_cases e : j = i
    · subst e; rw [Pi.single_eq_same, Pi.single_eq_same, one_mul]
    · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e, mul_zero, TensorProduct.tmul_zero]
end GlobalTheory.FinPl.Model
