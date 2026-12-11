-- Prove2me | Theorems.hex_0e.hex_bd.Thm_Mata2024_Bridges_switchSplicedCashWitness
-- name    : Mata2024.Bridges.switchSplicedCashWitness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:51:20.357262+00:00
-- url     : https://prove2.me/theorems/0ebd482a-cc7e-571b-8a5c-6b3c9da866a2
-- title:
--   Switch Spliced Cash Witness
-- statement:
--   Switch Spliced Cash Witness. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem Mata2024.Bridges.switchSplicedCashWitness {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (ρ : Policy Ω) (hρ : Admissible (S.single i) (S.q i+exitRate S i) x ρ)
    (z : E→ℕ→ℝ) (η : E→ℕ→Policy Ω) (hη : ∀ j n,switchAdmissible S j (z j n) (η j n))
    (K : E→ℝ→ℕ) (hmK : ∀ j, Measurable (K j)) (hK : ∀ j y,y ≤ z j (K j y)) :
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let μ (j : E) := (ENNReal.ofReal (S.rate i j / exitRate S i) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let J := Finset.univ.filter (fun j => j ≠ i)
    let w (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := ENNReal.ofReal (Real.exp (-S.q i*(a.1:ℝ)))
    ∃ (π : Policy Ω) (B R : ℝ≥0×(ℝ≥0→ℝ)→ℝ), Measurable B ∧ Measurable R ∧
      IsPolicy (P:=S.Pmap i) (F:=S.Fmap i) π ∧ (∀ᵐ ω ∂S.Pmap i, ∀ t,0 ≤ switchReserve S x π t ω) ∧
      (∀ᵐ ω ∂S.Psingle i, ∀ t, R (t,fun s => (S.single i).X s ω) = ρ.R t ω) ∧
      (∀ᵐ ω ∂S.Psingle i, ∀ T > (0:ℝ≥0),
       B (T,fun t => (S.single i).X t ω) =
         x+(S.single i).X T ω-leftLim (fun s : ℝ => ρ.L s.toNNReal ω) (T:ℝ)+
         leftLim (fun s : ℝ => ρ.R s.toNNReal ω) (T:ℝ)) ∧
      let y (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := B (a.1,a.2.1)+a.2.2
      let F (j : E) (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) : Policy Ω :=
        ⟨(η j (K j (y a))).L,fun t ω => (η j (K j (y a))).R t ω+(z j (K j (y a))-y a)⟩
      switchNPV S i π.L = dividendNPV (S.Psingle i) (S.q i+exitRate S i) ρ +
        ∑ j ∈ J,∫⁻ a,w a*switchNPV S j (F j a).L ∂μ j ∧
      switchNPV S i π.R = injectionNPV (S.Psingle i) (S.q i+exitRate S i) ρ +
        ∑ j ∈ J,∫⁻ a,w a*switchNPV S j (F j a).R ∂μ j := by sorry
