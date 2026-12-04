-- Prove2me | Theorems.hex_1e.hex_95.Thm_PositivityTheory_UnitaryDecomposition_proj_of
-- name    : PositivityTheory.UnitaryDecomposition.proj_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:39:58.017076+00:00
-- url     : https://prove2.me/theorems/1e953686-87ee-5842-b4e5-25f805365a73
-- title:
--   Unitary Decomposition: proj of
-- statement:
--   The Unitary Decomposition construction uses the proj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/ExistsIntertwiner.lean#L135-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/ExistsIntertwiner.lean#L135-L181

import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_BranchingTraces_FormTSingle
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_7b.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_Lev0_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal ComplexConjugate
open PositivityTheory PositivityTheory.UnitaryDecomposition
open Formalism.REAL Formalism.MainNotions.S Formalism.MainNotions.BridgeCSchur
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}
  {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {π : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → (H →L[ℂ] H)} {σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}

theorem PositivityTheory.UnitaryDecomposition.proj_of (hHe : HeBranching) [CompleteSpace H] [CompleteSpace H'] {lam : Fin (n + 1) → ℝ} {mu : Fin n → ℝ}
    (hF : Fits ε ε' e) (h1 : Formalism.QuantumDeterminants.IsHCParam lam) (h2 : Formalism.QuantumDeterminants.IsHCParam mu) (hπ : IsDS ε lam π) (hσ : IsDS ε' mu σ)
    (hW : HeWord ε lam ε' mu) (ν : Measure (UJ ε')) [ν.IsHaarMeasure] :
    ∃ (P : H →L[ℂ] H') (κ : ℝ), Intertw ε' e π σ P ∧ 0 < κ ∧ (∀ w, ‖ContinuousLinearMap.adjoint P w‖ = ‖w‖) ∧
      (∀ v w v' w' : H', Integrable (fun g : UJ ε' => ⟪w, σ (um g) v⟫_ℂ * conj ⟪w', σ (um g) v'⟫_ℂ) ν ∧
        ∫ g : UJ ε', ⟪w, σ (um g) v⟫_ℂ * conj ⟪w', σ (um g) v'⟫_ℂ ∂ν = κ * (⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ)) ∧
      ∀ w : H', ‖w‖ = 1 → Integrable (fun h : UJ ε' => ⟪w, σ (um h) w⟫_ℂ) ν →
        (∀ x : UJ ε', ∫ h : UJ ε', conj ⟪w, σ (um h) w⟫_ℂ * conj ⟪w, σ (um (h⁻¹ * x)) w⟫_ℂ ∂ν = κ * conj ⟪w, σ (um x) w⟫_ℂ) ∧
        ∀ a b : H, ∫ h : UJ ε', conj ⟪w, σ (um h) w⟫_ℂ * ⟪b, π (emb e (um h)) a⟫_ℂ ∂ν =
          κ * (⟪b, ContinuousLinearMap.adjoint P w⟫_ℂ * ⟪ContinuousLinearMap.adjoint P w, a⟫_ℂ) := by sorry
