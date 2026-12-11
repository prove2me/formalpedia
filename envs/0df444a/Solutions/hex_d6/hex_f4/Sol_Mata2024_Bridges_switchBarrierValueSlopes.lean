-- Prove2me | solution 1 for Mata2024.Bridges.switchBarrierValueSlopes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:44:53.595733+00:00
-- url     : https://prove2.me/submissions/5566e13b-7b1d-4249-b516-d56ae708685e

import Theorems.hex_8b.hex_71.Thm_Mata2024_Bridges_switchBarrierCashComparison
import Theorems.hex_26.hex_05.Thm_Mata2024_Bridges_switchNPVCumulativeComparison
import Theorems.hex_d7.hex_39.Thm_Mata2024_map_reflection
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (b : E → ℝ) (hb : Barriers S b) (i : E) (x y : ℝ) (hxy : x ≤ y) :
    0 ≤ Vb S β b y i-Vb S β b x i ∧ Vb S β b y i-Vb S β b x i ≤ (1+β)*(y-x) := by
  let π := switchBarrier S i b x
  let ρ := switchBarrier S i b y
  have Hx := Mata2024.map_reflection S hS β hβ b hb x i
  have Hy := Mata2024.map_reflection S hS β hβ b hb y i
  let δ := y-x
  have hd : 0 ≤ δ := sub_nonneg.mpr hxy
  have H := Mata2024.Bridges.switchBarrierCashComparison S hS.1 i x y hxy b hb π ρ Hx.1 Hy.1
  have hD (A B : ℝ≥0 → Ω → ℝ) (ha : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => A t ω) ∧
        0 ≤ A 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
      (hb : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => B t ω) ∧
        0 ≤ B 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => B s ω) (Ici t) t)
      (hf : switchNPV S i A < ⊤) (hg : switchNPV S i B < ⊤)
      (hp : ∀ᵐ ω ∂S.Pmap i, ∀ t, A t ω ≤ B t ω ∧ B t ω ≤ δ+A t ω) :
      0 ≤ (switchNPV S i B).toReal-(switchNPV S i A).toReal ∧
        (switchNPV S i B).toReal-(switchNPV S i A).toReal ≤ δ := by
    have hc := Mata2024.Bridges.switchNPVCumulativeComparison S hS.1 i 0 le_rfl A B ha hb
      (hp.mono (fun _ h t => by simpa only [zero_add] using (h t).1))
    simp only [ENNReal.ofReal_zero,zero_add] at hc
    have he := Mata2024.Bridges.switchNPVCumulativeComparison S hS.1 i δ hd B A hb ha
      (hp.mono (fun _ h t => (h t).2))
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hf.ne⟩) he
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hf.ne,ENNReal.toReal_ofReal hd] at ht
    exact ⟨sub_nonneg.mpr (ENNReal.toReal_mono hg.ne hc),by linarith⟩
  have pol (p : Policy Ω) (h : IsPolicy (P:=S.Pmap i) (F:=S.Fmap i) p) :
      (∀ᵐ ω ∂S.Pmap i, Monotone (fun t => p.L t ω) ∧
        0 ≤ p.L 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => p.L s ω) (Ici t) t) ∧
      (∀ᵐ ω ∂S.Pmap i, Monotone (fun t => p.R t ω) ∧
        0 ≤ p.R 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => p.R s ω) (Ici t) t) :=
    ⟨h.2.2.mono (fun _ h => ⟨h.1,h.2.2.1,h.2.2.2.2.1⟩),
      h.2.2.mono (fun _ h => ⟨h.2.1,h.2.2.2.1,h.2.2.2.2.2⟩)⟩
  have hL := hD π.L ρ.L (pol π Hx.1.1).1 (pol ρ Hy.1.1).1 Hx.2.2.1 Hy.2.2.1 (by
    filter_upwards [H] with ω ho
    intro t
    obtain ⟨hl,hr,hu⟩ := ho t
    unfold switchReserve at hu
    exact ⟨hl,by dsimp [δ]; linarith⟩)
  have hR := hD ρ.R π.R (pol ρ Hy.1.1).2 (pol π Hx.1.1).2 Hy.2.1.2.2 Hx.2.1.2.2 (by
    filter_upwards [H] with ω ho
    intro t
    obtain ⟨hl,hr,hu⟩ := ho t
    unfold switchReserve at hu
    exact ⟨hr,by dsimp [δ]; linarith⟩)
  have he (z : ℝ) (p : Policy Ω) (hz : p = switchBarrier S i b z)
      (hd : switchNPV S i p.L < ⊤) (hr : switchNPV S i p.R < ⊤) :
      Vb S β b z i = (switchNPV S i p.L).toReal-β*(switchNPV S i p.R).toReal := by
    unfold Vb
    rw [← hz]
    unfold switchValue
    rw [← EReal.coe_ennreal_toReal hd.ne,← EReal.coe_ennreal_toReal hr.ne,
      ← EReal.coe_mul,← EReal.coe_sub,EReal.toReal_coe]
  rw [he x π rfl Hx.2.2.1 Hx.2.1.2.2,he y ρ rfl Hy.2.2.1 Hy.2.1.2.2]
  have hb₀ : 0 ≤ β := by linarith
  constructor
  · have H := mul_nonneg hb₀ hR.1
    linarith [hL.1]
  · have H := mul_le_mul_of_nonneg_left hR.2 hb₀
    change _ ≤ (1+β)*δ
    linarith [hL.2]
