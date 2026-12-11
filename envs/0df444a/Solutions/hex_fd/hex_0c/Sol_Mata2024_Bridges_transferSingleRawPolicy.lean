-- Prove2me | solution 1 for Mata2024.Bridges.transferSingleRawPolicy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:20.334122+00:00
-- url     : https://prove2.me/submissions/5347444b-5e7e-4220-bf5a-bd1139311818

import Theorems.hex_b9.hex_76.Thm_Mata2024_Bridges_singleRawPolicyVersion
import Theorems.hex_fb.hex_ba.Thm_Mata2024_Bridges_rawDyadicPolicyValidity
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (ρ : Policy Ω) (x q : ℝ) (hρ : Admissible M q x ρ)
    (Y : Ω→ℝ≥0→ℝ) (hmY : Measurable Y)
    (hY : Q.map Y = P.map (fun ω s => M.X s ω))
    (hCd : ∀ᵐ ω ∂Q, ∀ t, ContinuousWithinAt (Y ω) (Ici t) t) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    ∃ (g h : (t : ℝ≥0)→(Iic t→ℝ)→ℝ) (L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ),
      (∀ t, Measurable (g t)) ∧ (∀ t, Measurable (h t)) ∧ Measurable L ∧ Measurable R ∧
      (∀ t W, L (t,W) = limUnder atTop (fun n => g (d n (C n t)) (fun s => W s.val))) ∧
      (∀ t W, R (t,W) = limUnder atTop (fun n => h (d n (C n t)) (fun s => W s.val))) ∧
      (∀ᵐ ω ∂P, ∀ t, L (t,fun s => M.X s ω) = ρ.L t ω ∧ R (t,fun s => M.X s ω) = ρ.R t ω) ∧
      ∀ᵐ ω ∂Q, Monotone (fun t => L (t,Y ω)) ∧ Monotone (fun t => R (t,Y ω)) ∧
        0 ≤ L (0,Y ω) ∧ 0 ≤ R (0,Y ω) ∧
        (∀ t,ContinuousWithinAt (fun s => L (s,Y ω)) (Ici t) t) ∧
        (∀ t,ContinuousWithinAt (fun s => R (s,Y ω)) (Ici t) t) ∧
        ∀ t, 0 ≤ x+Y ω t-L (t,Y ω)+R (t,Y ω) := by
  dsimp only
  let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
  let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
  let path (ω : Ω) (s : ℝ≥0) := M.X s ω
  have hmP : Measurable path := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  obtain ⟨g,hg,hGL,L,hmL,hL,hReadL⟩ :=
    Mata2024.Bridges.singleRawPolicyVersion P F M ρ.L hρ.1.1
      (hρ.1.2.2.mono (fun _ hw => hw.2.2.2.2.1))
  obtain ⟨h,hh,hGR,R,hmR,hR,hReadR⟩ :=
    Mata2024.Bridges.singleRawPolicyVersion P F M ρ.R hρ.1.2.1
      (hρ.1.2.2.mono (fun _ hw => hw.2.2.2.2.2))
  let A (t : ℝ≥0) (W : ℝ≥0→ℝ) := g t (fun s => W s.val)
  let B (t : ℝ≥0) (W : ℝ≥0→ℝ) := h t (fun s => W s.val)
  let e (v : ℕ×ℕ) := d v.1 v.2
  let K : Set (ℝ≥0→ℝ) := {u |
    (∀ k l : ℕ×ℕ, e k ≤ e l → A (e k) u ≤ A (e l) u ∧ B (e k) u ≤ B (e l) u) ∧
      ∀ k : ℕ×ℕ, 0 ≤ A (e k) u ∧ 0 ≤ B (e k) u ∧ 0 ≤ x+u (e k)-A (e k) u+B (e k) u}
  have hmA (t : ℝ≥0) : Measurable (A t) := (hg t).comp
    (measurable_pi_lambda _ (fun s : Iic t => measurable_pi_apply s.val))
  have hmB (t : ℝ≥0) : Measurable (B t) := (hh t).comp
    (measurable_pi_lambda _ (fun s : Iic t => measurable_pi_apply s.val))
  have hK := Mata2024.Bridges.rawDyadicPolicyValidity A B (fun t u => u t) (fun _ => x)
    hmA hmB measurable_pi_apply measurable_const
  have hmK : MeasurableSet K := hK.1
  have hPV (t : ℝ≥0) : ∀ᵐ ω ∂P, A t (path ω) = ρ.L t ω ∧ B t (path ω) = ρ.R t ω := by
    filter_upwards [hGL t,hGR t] with ω ho hp using ⟨ho,hp⟩
  have hp : ∀ᵐ ω ∂P, path ω ∈ K := by
    have H := ae_all_iff.mpr (fun k : ℕ×ℕ => hPV (e k))
    filter_upwards [H,hρ.1.2.2,hρ.2.1] with ω ho hP hRes
    refine ⟨fun k l h => ?_,fun k => ?_⟩
    · rw [(ho k).1,(ho l).1,(ho k).2,(ho l).2]
      exact ⟨hP.1 h,hP.2.1 h⟩
    · rw [(ho k).1,(ho k).2]
      exact ⟨hP.2.2.1.trans (hP.1 bot_le),hP.2.2.2.1.trans (hP.2.1 bot_le),hRes (e k)⟩
  have hq : ∀ᵐ ω ∂Q, Y ω ∈ K := by
    apply (ae_map_iff hmY.aemeasurable hmK).mp
    rw [hY]
    exact (ae_map_iff hmP.aemeasurable hmK).mpr hp
  refine ⟨g,h,L,R,hg,hh,hmL,hmR,hL,hR,?_,?_⟩
  · filter_upwards [hReadL,hReadR] with ω hl hr
    exact fun t => ⟨hl t,hr t⟩
  · filter_upwards [hq,hCd] with ω ho hC
    simpa only [hL,hR,A,B] using hK.2 (Y ω) ho hC
