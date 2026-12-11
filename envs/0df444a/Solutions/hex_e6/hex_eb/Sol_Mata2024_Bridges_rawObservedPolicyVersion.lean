-- Prove2me | solution 1 for Mata2024.Bridges.rawObservedPolicyVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:01:17.92356+00:00
-- url     : https://prove2.me/submissions/e66d86fc-07a1-49ea-b60d-267affb3e0a6

import Theorems.hex_24.hex_c8.Thm_Mata2024_Bridges_switchAdaptedPolicyPrefixVersions
import Theorems.hex_15.hex_29.Thm_Mata2024_Bridges_strictDyadicApproximants
import Theorems.hex_f8.hex_3c.Thm_Mata2024_Bridges_rawStrictDyadicEvaluation
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (A : ℝ≥0→Ω→ℝ) (hA : Adapted (S.Fmap i) A)
    (hC : ∀ᵐ ω ∂S.Pmap i, ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (O : ℝ≥0×U → ℝ×E) (hO : Measurable O) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    ∃ G : (t : ℝ≥0) → (Iic t → ℝ×E) → ℝ,
      (∀ t, Measurable (G t)) ∧
      ∃ V : ℝ≥0×U → ℝ, Measurable V ∧
        (∀ (t : ℝ≥0) (u : U),
          V (t,u) = limUnder atTop (fun n => G (d n (C n t)) (fun s => O (s.val,u)))) ∧
        ∀ᵐ ω ∂S.Pmap i, ∀ u : U, (∀ t, O (t,u) = (S.X t ω,S.H t ω)) →
          ∀ t, V (t,u) = A t ω := by
  dsimp only
  let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
  let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
  obtain ⟨G,hmG,hEq⟩ :=
    Mata2024.Bridges.switchAdaptedPolicyPrefixVersions S hS i A hA
  let F (t : ℝ≥0) (u : U) := G t (fun s => O (s.val,u))
  have hmF (t : ℝ≥0) : Measurable (F t) := (hmG t).comp
    (measurable_pi_lambda _ (fun s => hO.comp (measurable_const.prodMk measurable_id)))
  let V (p : ℝ≥0×U) := limUnder atTop (fun n => F (d n (C n p.1)) p.2)
  have hmV : Measurable V := Mata2024.Bridges.rawStrictDyadicEvaluation F hmF
  refine ⟨G,hmG,V,hmV,fun _ _ => rfl,?_⟩
  have H : ∀ᵐ ω ∂S.Pmap i, ∀ n k : ℕ,
      A (d n k) ω = G (d n k) (fun s => (S.X s.val ω,S.H s.val ω)) :=
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun k => hEq (d n k)))
  filter_upwards [H,hC] with ω ho hC
  intro u hu t
  have E (n : ℕ) : F (d n (C n t)) u = A (d n (C n t)) ω := by
    exact (congrArg (G (d n (C n t))) (funext (fun s => hu s.val))).trans (ho n (C n t)).symm
  have ht := (Mata2024.Bridges.strictDyadicApproximants).2 t
  have Ht : Tendsto (fun n => d n (C n t)) atTop (𝓝[Ici t] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.2,Eventually.of_forall (fun n => (ht.1 n).le)⟩
  have hv := ((hC t).tendsto.comp Ht).limUnder_eq
  simpa only [V,E,Function.comp_def] using hv
