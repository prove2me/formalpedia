-- Prove2me | solution 1 for GlobalTheory.KTypeHighest.isWtOn_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:28:18.051184+00:00
-- url     : https://prove2.me/submissions/36c8c97c-deda-4535-a31f-f55215783808

import Mathlib
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_53.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStableSubspaceHasWeightVectorStatement
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteTorusWeightsFiniteDimensionalSubspaceStatement
import Definitions.hex_38.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactSpanHighestWeightLineStatement
import Definitions.hex_d8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKEquivariantGraphGoursatStatement
import Definitions.hex_3d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactIrreducibleHasHighestWeightAndIso
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.KTypeHighest
variable {n : ℕ}
variable {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.KTypeHighest
theorem _root_.solution {S S' : Submodule ℂ H} (hKS : Formalism.MainNotions.S.IsKStableOn ε ρ S)
    (hKS' : Formalism.MainNotions.S.IsKStableOn ε ρ S') (hbot : S ⊓ S' = ⊥) {μ : Fin n → ℝ} {s s' : H} (hs : s ∈ S)
    (hs' : s' ∈ S') (hw : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) ρ μ (s + s')) :
    Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) ρ μ s ∧ Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) ρ μ s' := by
  have key : ∀ θ : Fin n → ℝ, Matrix.diagonal (fun a => Complex.exp ((θ a : ℂ) * Complex.I)) ∈ Formalism.REAL.Kset ε →
      ρ (Matrix.diagonal (fun a => Complex.exp ((θ a : ℂ) * Complex.I))) s -
        Complex.exp (((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I) • s = 0 ∧
      ρ (Matrix.diagonal (fun a => Complex.exp ((θ a : ℂ) * Complex.I))) s' -
        Complex.exp (((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I) • s' = 0 := by
    intro θ hθ
    set D := Matrix.diagonal (fun a => Complex.exp ((θ a : ℂ) * Complex.I))
    set c := Complex.exp (((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I)
    have h := hw θ hθ
    rw [map_add, smul_add] at h
    have e1 : ρ D s - c • s = c • s' - ρ D s' := by
      rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
    have hm1 : ρ D s - c • s ∈ S := S.sub_mem (hKS D hθ s hs) (S.smul_mem c hs)
    have hm2 : ρ D s - c • s ∈ S' := by
      rw [e1]; exact S'.sub_mem (S'.smul_mem c hs') (hKS' D hθ s' hs')
    have h0 : ρ D s - c • s = 0 := by
      have := Submodule.mem_inf.2 ⟨hm1, hm2⟩
      rw [hbot] at this
      exact (Submodule.mem_bot ℂ).1 this
    refine ⟨h0, ?_⟩
    rw [e1] at h0
    rw [← neg_sub, h0, neg_zero]
  exact ⟨fun θ hθ => sub_eq_zero.1 (key θ hθ).1, fun θ hθ => sub_eq_zero.1 (key θ hθ).2⟩
end GlobalTheory.KTypeHighest
