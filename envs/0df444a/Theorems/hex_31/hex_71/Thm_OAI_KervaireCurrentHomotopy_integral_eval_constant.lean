-- Prove2me | Theorems.hex_31.hex_71.Thm_OAI_KervaireCurrentHomotopy_integral_eval_constant
-- name    : OAI.KervaireCurrentHomotopy.integral_eval_constant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T18:24:30.664912+00:00
-- url     : https://prove2.me/theorems/31713c1d-c358-482b-b75c-fce4644e9b64
-- title:
--   Integrated closed forms are constant along a flow
-- statement:
--   Let $S$ be a compact space with a finite measure, $e:S\to E$ continuous, and $\omega$ a smooth $(n+1)$-form on $\mathbb R\times E$. Let $V_0,\dots,V_{n+1}$ be smooth vector fields with $V_0=(1,0)$ the time direction, satisfying three conditions. First, $\int dg(V_i)=0$ over $S$ for $i\ne0$ and every smooth $g$, so the fields are divergence-free. Second, $\omega$ vanishes on the Lie brackets $[V_i,V_j]$ completed by the remaining fields. Third, $d\omega=0$ on the fields. Then
--   $$
--   t\mapsto\int_S\omega_{(t,e(x))}\bigl(V_1,\dots,V_{n+1}\bigr)\,d\mu(x)
--   $$
--   is constant.
--
--   This is the homotopy invariance of currents integrated over an invariant family.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/GroupTheory/Kervaire/HaarCurrents.lean#L126-L185

import Mathlib
import Definitions.hex_99.hex_e0.Def_Kervaire
import Definitions.hex_0f.hex_79.Def_OAI_GroupTheory_Kervaire_Reductions
import Definitions.hex_ba.hex_3e.Def_OAI_GroupTheory_Kervaire_PermutationCycles
import Definitions.hex_f1.hex_d5.Def_OAI_GroupTheory_Kervaire_Components
import Definitions.hex_ae.hex_92.Def_OAI_GroupTheory_Kervaire_Suppression
import Definitions.hex_9c.hex_f3.Def_OAI_GroupTheory_Kervaire_ComponentFibers
import Definitions.hex_37.hex_a0.Def_OAI_GroupTheory_Kervaire_StrongLimits
import Definitions.hex_a0.hex_98.Def_OAI_GroupTheory_Kervaire_SpectralMeasures
import Definitions.hex_ea.hex_34.Def_OAI_GroupTheory_Kervaire_SpectralLogarithm
import Definitions.hex_40.hex_aa.Def_OAI_GroupTheory_Kervaire_ScalarPhase
import Definitions.hex_83.hex_eb.Def_OAI_GroupTheory_Kervaire_TraceCalculus
import Definitions.hex_a5.hex_bd.Def_OAI_GroupTheory_Kervaire_SpectralApproximation
import Definitions.hex_e8.hex_5f.Def_OAI_GroupTheory_Kervaire_PhaseSubadditivity
import Definitions.hex_f8.hex_a0.Def_OAI_GroupTheory_Kervaire_PhaseNaturality
import Definitions.hex_3f.hex_e9.Def_OAI_GroupTheory_Kervaire_PhaseGrids
import Definitions.hex_89.hex_08.Def_OAI_GroupTheory_Kervaire_RegularOperators
import Definitions.hex_91.hex_da.Def_OAI_GroupTheory_Kervaire_MatrixTrace
import Definitions.hex_7b.hex_3a.Def_OAI_GroupTheory_Kervaire_MatrixShifts
import Definitions.hex_c0.hex_74.Def_OAI_GroupTheory_Kervaire_WeightedCycles
import Definitions.hex_51.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseFaithfulness
import Definitions.hex_16.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseDimension
import Definitions.hex_2e.hex_80.Def_OAI_GroupTheory_Kervaire_MixingOperators
import Definitions.hex_2b.hex_d8.Def_OAI_GroupTheory_Kervaire_HaarCurrents

open OAI
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open KervaireHaarFlow VectorField ContinuousAlternatingMap
open scoped ContDiff
variable {S E : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [BorelSpace S] [SecondCountableTopology S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure S} [IsFiniteMeasure μ]

theorem OAI.KervaireCurrentHomotopy.integral_eval_constant {n : ℕ} {e : S → E} (he : Continuous e)
    {form : (ℝ × E) → (ℝ × E) [⋀^Fin (n+1)]→L[ℝ] ℝ}
    (hf : ContDiff ℝ ∞ form)
    {V : Fin (n+2) → (ℝ × E) → (ℝ × E)} (hV : ∀ i, ContDiff ℝ ∞ (V i))
    (hVzero : ∀ p, V 0 p = (1, 0))
    (hdiv : ∀ (t : ℝ) (i : Fin (n+2)), i ≠ 0 → ∀ (g : (ℝ × E) → ℝ),
      ContDiff ℝ ∞ g →
      (∫ x, fderiv ℝ g (t,e x) (V i (t,e x)) ∂μ) = 0)
    (hbracket : ∀ (t : ℝ) (x : S) (i j : Fin (n+1)), i ≤ j →
      form (t,e x) (Matrix.vecCons (lieBracket ℝ (V i.castSucc) (V j.succ) (t,e x))
        (j.removeNth (i.castSucc.removeNth (fun l ↦ V l (t,e x))))) = 0)
    (hclosed : ∀ (t : ℝ) (x : S),
      extDeriv form (t,e x) (fun l ↦ V l (t,e x)) = 0) (t₀ t₁ : ℝ) :
    (∫ x, form (t₀,e x) ((0 : Fin (n+2)).removeNth (fun l ↦ V l (t₀,e x))) ∂μ) =
    (∫ x, form (t₁,e x) ((0 : Fin (n+2)).removeNth (fun l ↦ V l (t₁,e x))) ∂μ) := by sorry
