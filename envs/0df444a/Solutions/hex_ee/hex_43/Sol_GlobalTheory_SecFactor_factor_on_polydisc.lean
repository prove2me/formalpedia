-- Prove2me | solution 1 for GlobalTheory.SecFactor.factor_on_polydisc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:11:59.457593+00:00
-- url     : https://prove2.me/submissions/04a201e2-9047-46a0-8d95-ddb4262d231f

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_c1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoordStatement
import Definitions.hex_7f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseMapCoordDerivativeNeZeroStatement
import Definitions.hex_9e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSmoothPotentialGlueStatement
import Definitions.hex_03.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydisc
import Theorems.hex_5a.hex_1c.Thm_GlobalTheory_SecFactor_key_factor
import Theorems.hex_6d.hex_30.Thm_GlobalTheory_T_local_smooth_potential_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.SecFactor
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.SecFactor
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ}
    (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)),
    IsBoundary A L s D → IsAdaptedPolydisc A D ψ σ → ∀ i, ∃ f : (Fin e → ℂ) → ℝ,
      ContDiffOn ℝ ∞ f (Metric.ball (0 : Fin e → ℂ) 1) ∧ ∀ z ∈ Metric.ball (0 : Fin e → ℂ) 1,
        normSec (L i) (s i) (ψ.symm z) ^ 2 = Option.elim (σ i) 1 (fun k => ‖z k‖ ^ 2) * Real.exp (-f z) := by
  intro e X _ A m L s D ψ σ hB hP i
  refine GlobalTheory.T.local_smooth_potential_glue (fun z => normSec (L i) (s i) (ψ.symm z) ^ 2)
    (fun z => Option.elim (σ i) 1 (fun k => ‖z k‖ ^ 2)) _ Metric.isOpen_ball ?_
    (fun z0 hz0 => key_factor A L s D ψ σ hB hP i z0 hz0)
  cases h : σ i with
  | none => simp
  | some k =>
    have : {z : Fin e → ℂ | Option.elim (some k) (1 : ℝ) (fun k => ‖z k‖ ^ 2) ≠ 0} =
        (fun z : Fin e → ℂ => z k) ⁻¹' {0}ᶜ := by
      ext z; simp
    rw [this]
    exact (dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_eval k)
end GlobalTheory.SecFactor
