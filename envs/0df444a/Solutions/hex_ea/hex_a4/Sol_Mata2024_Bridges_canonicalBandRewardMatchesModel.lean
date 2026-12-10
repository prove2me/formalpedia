-- Prove2me | solution 1 for Mata2024.Bridges.canonicalBandRewardMatchesModel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:10:29.783881+00:00
-- url     : https://prove2.me/submissions/1bff408d-0951-4758-8e55-bd3108254e0b

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b α : ℝ) (hb : 0<b) (f : ℝ→ℝ) (G : ℝ × (ℝ≥0→ℝ)→ℝ)
    (hG : ∀ x : ℝ, ∀ p : ℝ≥0→ℝ, IsCadlag p →
        let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
        G (x,p)=∫ t in Ici (0:ℝ),Real.exp (-α*t)*f (Y t-Lst Y b t+Rst Y b t)) :
    ∀ x, fullOccupation M α x (barrier M b x) f = ∫ ω,G (x,fun t => M.X t ω) ∂P := by
  intro x
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let π := barrier M b x
  have hh := (Noba2021.reflection_exists P F N b x (Or.inl hb)).1
  unfold fullOccupation occupation
  apply integral_congr_ae
  filter_upwards [hh.1.2.2,hh.2,M.levy.cadlag_ae] with ω ho hband hp
  let p (t : ℝ≥0) := M.X t ω
  let Q (t : ℝ≥0) := x+p t
  let Y (t : ℝ) := if t<0 then 0 else Q t.toNNReal
  have hY : PathHyp Y b := Noba2021.Bridges.initialAtomPathHyp p hp x b hb
  obtain ⟨A,B,hA0,hB0,hAB,hC,hAm,hBm,_⟩ :=
    Noba2021.Bridges.policyBarrierPathBundle Q _ _ b hb.le ho.1 ho.2.1 ho.2.2.1
      ho.2.2.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2 hband.1 hband.2.1 hband.2.2.1 hband.2.2.2
  obtain ⟨hAe,hBe⟩ := Noba2021.Bridges.largerBandCanonicalMatch Y b hY A B hA0 hB0 hC hAm hBm
  change _ = G (x,p)
  rw [hG x p hp]
  apply setIntegral_congr_fun measurableSet_Ici
  intro t ht
  have h0 : ¬ t<0 := not_lt.mpr ht
  change (if (t.toNNReal : WithTop ℝ≥0)<⊤ then Real.exp (-α*t)*
    f (reserve M x π t.toNNReal ω) else 0) = Real.exp (-α*t)*f (Y t-Lst Y b t+Rst Y b t)
  rw [if_pos (WithTop.coe_lt_top _),show Y t=x+M.X t.toNNReal ω from if_neg h0,←hAe,←hBe]
  unfold reserve
  have hL : A t = π.L t.toNNReal ω := by
    have H := (hAB t.toNNReal).1
    change A (t.toNNReal:ℝ)=π.L t.toNNReal ω at H
    simpa only [Real.coe_toNNReal _ ht] using H
  have hR : B t = π.R t.toNNReal ω := by
    have H := (hAB t.toNNReal).2
    change B (t.toNNReal:ℝ)=π.R t.toNNReal ω at H
    simpa only [Real.coe_toNNReal _ ht] using H
  rw [hL,hR]
