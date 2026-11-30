-- Prove2me | Theorems.hex_0a.hex_86.Thm_GlobalTheory_SepReal_CoefProjProof_schur_conv
-- name    : GlobalTheory.SepReal.CoefProjProof.schur_conv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:50:14.103867+00:00
-- url     : https://prove2.me/theorems/0a86943e-6f2a-5879-bf5e-da28cb54997b
-- title:
--   Coef Proj Proof: schur conv
-- statement:
--   The Coef Proj Proof construction uses the schur conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoefficientProjection.lean#L221-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoefficientProjection.lean#L221-L233

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
noncomputable section
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.CoefProjProof
open GlobalTheory.SepReal.UnitaryMatrixFamily
variable {n : ℕ} {ε' : Fin n → Bool} {H' K : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem GlobalTheory.SepReal.CoefProjProof.schur_conv (σ : Mat n → (H' →L[ℂ] H')) (d : ℝ) (w : H') (hσ : IsURepOn (UJset ε') σ)
    (hfd : IsFdeg (muG ε') σ d) (g k : UJ ε') :
    ∫ h, ⟪w, σ (umat h) w⟫_ℂ * star ⟪w, σ (umat (g⁻¹ * (h * k))) w⟫_ℂ ∂muG ε' =
      ⟪w, σ (umat g) w⟫_ℂ * star ⟪w, σ (umat k) w⟫_ℂ / d := by sorry
