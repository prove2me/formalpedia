-- Prove2me | solution 1 for Formalism.IndefR.Fin.integrableOn_of_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:16:14.993616+00:00
-- url     : https://prove2.me/submissions/54a00c57-fbf0-458a-a01b-8c1e01a1876b

import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Theorems.hex_99.hex_73.Thm_Formalism_IndefR_Fin_bdd_of_periodic
import Theorems.hex_8d.hex_68.Thm_Formalism_IndefR_Fin_measure_FD_lt_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)
namespace Formalism.IndefR.Fin
theorem _root_.solution {E' : Type*} [NormedAddCommGroup E'] [SecondCountableTopology E'] (g : MO S T → E') (hg : Continuous g)
    (hp : ∀ a z, ‖g (ratW T S a + z)‖ = ‖g z‖) (μ : Measure (MO S T)) (𝓕 : Set (MO S T))
    (hμ : μ.IsAddHaarMeasure) (h𝓕 : IsAddFundamentalDomain (ratL T S) 𝓕 μ) : IntegrableOn g 𝓕 μ := by
  obtain ⟨C, hC⟩ := bdd_of_periodic S T g hg hp
  exact Measure.integrableOn_of_bounded (measure_FD_lt_top S T μ 𝓕 hμ h𝓕).ne
    hg.aestronglyMeasurable (ae_of_all _ hC)
end Formalism.IndefR.Fin
