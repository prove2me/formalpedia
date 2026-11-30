-- Prove2me | solution 2 for OAI.BalancedTransport.FiniteMachine.lift_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T06:41:30.054998+00:00
-- url     : https://prove2.me/submissions/57b96a22-37a1-4f9d-adf7-6404e37887cd

-- Generated from openai/math@1581d4c lean/OAI/MathematicalPhysics/NavierStokes/BalancedTransport/MachineHalting.lean:L214-L234
-- (upload_full_project.md Phase 4): solution for node OAI.BalancedTransport.FiniteMachine.lift_step. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_24.hex_5e.Def_BalancedThreeStack
import Definitions.hex_2b.hex_cf.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FlatBounds
import Definitions.hex_72.hex_9d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveArithmetic
import Definitions.hex_c2.hex_e0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RationalAlgorithms
import Definitions.hex_d6.hex_3a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveExp
import Definitions.hex_66.hex_4e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderRules
import Definitions.hex_fe.hex_9e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_PrefixCoding
import Definitions.hex_f0.hex_d4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_BoxCoding
import Definitions.hex_b2.hex_18.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Work
import Definitions.hex_23.hex_43.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_TimeRegularity
import Definitions.hex_2a.hex_63.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FieldBounds
import Definitions.hex_1d.hex_b4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_CompactFamilies
import Definitions.hex_93.hex_f1.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ResidualRegularity
import Definitions.hex_7d.hex_ed.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RhoAlgorithms
import Definitions.hex_ed.hex_de.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveLog
import Definitions.hex_b8.hex_1b.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericPrograms
import Definitions.hex_6b.hex_20.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ComputabilityRules
import Definitions.hex_17.hex_b0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_MachineRecursion
import Definitions.hex_23.hex_96.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FiniteSimulator
import Definitions.hex_46.hex_f6.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_UniversalInput
import Definitions.hex_50.hex_45.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericBounds
import Definitions.hex_62.hex_61.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericEvaluation
import Definitions.hex_97.hex_cc.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericDifferentiation
import Definitions.hex_1c.hex_4c.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericScopes
import Definitions.hex_be.hex_f6.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericJets
import Definitions.hex_bf.hex_d5.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericAlgebra
import Definitions.hex_54.hex_c7.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Elementary
import Definitions.hex_71.hex_72.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EnergyCurve
import Definitions.hex_48.hex_07.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Sobolev
import Definitions.hex_da.hex_26.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EnergySlice
import Definitions.hex_8e.hex_5c.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Loading
import Definitions.hex_9a.hex_0d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Periodic
import Definitions.hex_51.hex_4a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Motion
import Definitions.hex_ca.hex_79.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Parking
import Definitions.hex_24.hex_5d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Deformation
import Definitions.hex_0a.hex_7e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ElementaryMotion
import Definitions.hex_71.hex_1f.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ElementaryCalculus
import Definitions.hex_71.hex_02.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderSimulation
import Definitions.hex_b9.hex_84.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_MachineHalting
import Theorems.hex_61.hex_78.Thm_OAI_BalancedTransport_FiniteMachine_Represents_advance

-- ---- from OAI.MathematicalPhysics.NavierStokes.BalancedTransport.MachineHalting ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

noncomputable section
namespace BalancedTransport.Recorder.Checkpoint

end BalancedTransport.Recorder.Checkpoint
end

noncomputable section
namespace BalancedTransport.FiniteMachine

end BalancedTransport.FiniteMachine
end

noncomputable section
namespace BalancedTransport.TapeConfiguration

end BalancedTransport.TapeConfiguration
end

noncomputable section
namespace BalancedTransport.FiniteMachine
open Recorder
open Stream'

end BalancedTransport.FiniteMachine
end

noncomputable section
namespace BalancedTransport.FiniteMachine.Represents
open Recorder
open Stream'
variable {M : FiniteMachine} {w : M.WorkConfiguration} {c : TapeConfiguration M}

end BalancedTransport.FiniteMachine.Represents
end

noncomputable section
namespace BalancedTransport.Recorder.Checkpoint

theorem next_state {Q Γ : Type*} (M : Machine Q Γ) (w : Checkpoint Q Γ) :
    (w.next M).state = (M.transition w.state w.current).state := by
  cases hm : (M.transition w.state w.current).move <;>
    simp only [next, hm]
  cases w.right <;> rfl

end BalancedTransport.Recorder.Checkpoint
end

noncomputable section
namespace BalancedTransport.FiniteMachine
open Recorder
variable {M : FiniteMachine}

theorem lift_step {c d : TapeConfiguration M} {w : M.WorkConfiguration}
    (h : machineStep M c = some d) (hs : w.state = some c.state)
    (ht : Represents M w c) :
    Checkpoint.WorkStep M.normalized w (w.next M.normalized) ∧
    (w.next M.normalized).state = some d.state ∧
    Represents M (w.next M.normalized) d := by
  cases hv : M.transition c.state (c.tape c.head) with
  | none => simp [machineStep, hv] at h
  | some v =>
      have hd : c.advance v = d := by
        cases hm : v.move <;>
          simpa only [machineStep, hv, Option.map_some, Option.some.injEq,
            TapeConfiguration.advance, hm] using h
      subst d
      have hv' : M.normalized.transition w.state w.current =
          ⟨some v.state, v.write, v.move⟩ := by
        simp [normalized, hs, ht.current, hv]
      refine ⟨⟨?_, rfl⟩, ?_, ht.advance v hv'⟩
      · simp [normalized, hs]
      · rw [Checkpoint.next_state, hv']
        rfl

end BalancedTransport.FiniteMachine
end

end OAI

-- ---- platform node ----
open OAI OAI.BalancedTransport OAI.BalancedTransport.FiniteMachine
open Recorder


theorem solution : type_of% @_root_.OAI.BalancedTransport.FiniteMachine.lift_step := @_root_.OAI.BalancedTransport.FiniteMachine.lift_step
