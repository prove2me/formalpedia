-- Prove2me | solution 1 for Mata2024.map_reflection
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:14:15.847666+00:00
-- url     : https://prove2.me/submissions/1fc2502a-d6db-4ee7-9744-84056b2ea8db
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_3d.hex_8b.Thm_Mata2024_Bridges_switchBarrierAdaptedExistence
import Theorems.hex_c0.hex_48.Thm_Mata2024_Bridges_switchBarrierUniqueness
import Theorems.hex_86.hex_ad.Thm_Mata2024_Bridges_switchCashUpperBoundWithEnvelope
import Theorems.hex_70.hex_6a.Thm_Mata2024_Bridges_switchBarrierInjectionFinite
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (b : E → ℝ) (hb : Barriers S b) (x : ℝ) (i : E) :
  IsSwitchBarrier S i b x (switchBarrier S i b x) ∧
    switchAdmissible S i x (switchBarrier S i b x) ∧
    switchNPV S i (switchBarrier S i b x).L < ⊤ ∧
    ∀ π : Policy Ω, IsSwitchBarrier S i b x π →
      ∀ᵐ ω ∂S.Pmap i, ∀ t, π.L t ω = (switchBarrier S i b x).L t ω ∧
        π.R t ω = (switchBarrier S i b x).R t ω := by
  classical
  have hex := Mata2024.Bridges.switchBarrierAdaptedExistence S hS.1 i x b hb
  have hSbar : IsSwitchBarrier S i b x (switchBarrier S i b x) := by
    unfold switchBarrier
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hR := Mata2024.Bridges.switchBarrierInjectionFinite S hS i x b hb (switchBarrier S i b x) hSbar
  have hReserve : ∀ᵐ ω ∂S.Pmap i, ∀ t, 0 ≤ switchReserve S x (switchBarrier S i b x) t ω :=
    hSbar.2.mono (fun _ hw t => (hw.1 t).1)
  have hAdm : switchAdmissible S i x (switchBarrier S i b x) := ⟨hSbar.1,hReserve,hR⟩
  let u := max 0 x
  have hx : x ≤ u := le_max_right _ _
  have hu : 0 ≤ u := le_max_left _ _
  have hAdm' : switchAdmissible S i u (switchBarrier S i b x) := by
    refine ⟨hSbar.1,?_,hR⟩
    filter_upwards [hReserve] with ω ho
    intro t
    have H := ho t
    unfold switchReserve at H ⊢
    linarith
  obtain ⟨C,hC,hcash⟩ := Mata2024.Bridges.switchCashUpperBoundWithEnvelope S hS i
  have hL : switchNPV S i (switchBarrier S i b x).L < ⊤ :=
    (hcash u hu (switchBarrier S i b x) hAdm').trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hC⟩,hR⟩)
  refine ⟨hSbar,hAdm,hL,fun π hπ => ?_⟩
  have hB (j : E) : 0 ≤ b j := (hb j).elim (fun h => h.le) (fun h => h.1.symm.le)
  exact Mata2024.Bridges.switchBarrierUniqueness S i b hB x π (switchBarrier S i b x) hπ hSbar
