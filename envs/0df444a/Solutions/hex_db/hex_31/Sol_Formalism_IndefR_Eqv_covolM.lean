-- Prove2me | solution 1 for Formalism.IndefR.Eqv.covolM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:21:13.058602+00:00
-- url     : https://prove2.me/submissions/8318b198-5782-4394-912e-c02e68428f48

import Definitions.hex_a0.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_96.hex_b4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FDMSubCompact
import Theorems.hex_a3.hex_8a.Thm_Formalism_IndefR_Eqv_FDM_sub_compact
import Theorems.hex_c1.hex_04.Thm_Formalism_IndefR_Eqv_isAddFD_FDM
import Theorems.hex_91.hex_f9.Thm_Formalism_IndefR_Eqv_countable_ratMx
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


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
  IsDedekindDomain NumberField Formalism.IndefR.PHeisFC
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (m n : ℕ) (μ : Measure (Mx D m n)) [hμ : μ.IsAddHaarMeasure] (𝓕 : Set (Mx D m n))
    (h𝓕 : IsAddFundamentalDomain (ratMx D m n) 𝓕 μ) : μ 𝓕 < ⊤ ∧ μ 𝓕 ≠ 0 := by
  have := countable_ratMx (D := D) m n
  have : MeasurableConstVAdd (ratMx D m n) (Mx D m n) :=
    ⟨fun c => (continuous_const.add continuous_id).measurable⟩
  have : VAddInvariantMeasure (ratMx D m n) (Mx D m n) μ :=
    ⟨fun c s _ => measure_preimage_add μ (c : Mx D m n) s⟩
  obtain ⟨K, hK, hsub⟩ := FDM_sub_compact (D := D) m n
  refine ⟨?_, h𝓕.measure_ne_zero (NeZero.ne μ)⟩
  rw [h𝓕.measure_eq (isAddFD_FDM m n μ)]
  exact lt_of_le_of_lt (measure_mono hsub) hK.measure_lt_top
end Formalism.IndefR.Eqv
