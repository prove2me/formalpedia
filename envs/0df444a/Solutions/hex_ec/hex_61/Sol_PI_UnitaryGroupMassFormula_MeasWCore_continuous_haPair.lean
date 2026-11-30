-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.MeasWCore.continuous_haPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:56:30.810695+00:00
-- url     : https://prove2.me/submissions/7ebbcfaa-06b5-4cf4-886f-ca82e53ea7a5

import Mathlib
import Definitions.hex_9e.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousTensMap
import Definitions.hex_93.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContSplit
import Definitions.hex_70.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousHAIff
import Theorems.hex_30.hex_89.Thm_PI_UnitaryGroupMassFormula_MeasWCore_continuous_HA_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.MeasWCore
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures NumberField MeasureTheory Topology
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {n : ℕ}
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
namespace PI.UnitaryGroupMassFormula.MeasWCore
theorem _root_.solution :
    Continuous (fun p : HA (Ainf F) σ J × HA (Af F) σ J => haPair σ J p.1 p.2) := by
  have hm1 : Continuous fun p : HA (Ainf F) σ J × HA (Af F) σ J =>
      Units.val (HA.mat _ σ J p.1) :=
    ((continuous_HA_iff σ J).1 continuous_id).1.comp continuous_fst
  have hm2 : Continuous fun p : HA (Ainf F) σ J × HA (Af F) σ J =>
      Units.val (HA.mat _ σ J p.2) :=
    ((continuous_HA_iff σ J).1 continuous_id).1.comp continuous_snd
  have hi1 : Continuous fun p : HA (Ainf F) σ J × HA (Af F) σ J =>
      Units.val (HA.mat _ σ J p.1)⁻¹ :=
    ((continuous_HA_iff σ J).1 continuous_id).2.comp continuous_fst
  have hi2 : Continuous fun p : HA (Ainf F) σ J × HA (Af F) σ J =>
      Units.val (HA.mat _ σ J p.2)⁻¹ :=
    ((continuous_HA_iff σ J).1 continuous_id).2.comp continuous_snd
  have hglM : ∀ {X : Type} [TopologicalSpace X] {a : X → Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)}
      {b : X → Matrix (Fin n) (Fin n) (Af F ⊗[F] E)}, Continuous a → Continuous b →
      Continuous fun x => glM (a x) (b x) := by
    intro X _ a b ha hb
    refine continuous_pi fun i => continuous_pi fun j => ?_
    show Continuous fun x => (splH (F := F) (E := E)).symm (a x i j, b x i j)
    exact splH.symm.continuous.comp
      (((continuous_apply j).comp ((continuous_apply i).comp ha)).prodMk
        ((continuous_apply j).comp ((continuous_apply i).comp hb)))
  rw [continuous_HA_iff]
  exact ⟨hglM hm1 hm2, hglM hi1 hi2⟩
end PI.UnitaryGroupMassFormula.MeasWCore
