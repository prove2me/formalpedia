-- Prove2me | Theorems.hex_2a.hex_d5.Thm_GlobalTheory_LowestKTypeDetermines_wt_perm
-- name    : GlobalTheory.LowestKTypeDetermines.wt_perm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:40:16.46242+00:00
-- url     : https://prove2.me/theorems/2ad50635-98ad-5b13-984e-60dec4be664b
-- title:
--   Lowest KType Determines: wt perm
-- statement:
--   The Lowest KType Determines construction uses the wt perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KTypesAboveOfDsClass.lean#L93-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KTypesAboveOfDsClass.lean#L93-L103

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.LowestKTypeDetermines
variable {n : ℕ} {ε ε' : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {τ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}

theorem GlobalTheory.LowestKTypeDetermines.wt_perm (s : Equiv.Perm (Fin n)) (hε : ∀ a, ε' a = ε (s a))
    (hσ : ∀ g, σ' g = σ (g.submatrix s.symm s.symm)) {μ : Fin n → ℝ} {v : H}
    (hv : IsWtOn (Kset ε) σ μ v) : IsWtOn (Kset ε') σ' (μ ∘ s) v := by sorry
