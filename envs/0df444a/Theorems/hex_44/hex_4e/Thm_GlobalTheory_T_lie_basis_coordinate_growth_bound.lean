-- Prove2me | Theorems.hex_44.hex_4e.Thm_GlobalTheory_T_lie_basis_coordinate_growth_bound
-- name    : GlobalTheory.T.lie_basis_coordinate_growth_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:06:37.058661+00:00
-- url     : https://prove2.me/theorems/444e1af5-fe79-5bf5-afa7-a37b82d0c074
-- title:
--   T: lie basis coordinate growth bound
-- statement:
--   The T construction uses the lie basis coordinate growth bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBoundStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBoundStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ce.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieBasisCoordinateGrowthBound
import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_91.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditiveStatement
import Definitions.hex_de.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieBasisCoordinateGrowthBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lie_basis_coordinate_growth_bound : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G) (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) {d : ℕ} (b : Fin d → Matrix (Fin n) (Fin n) ℂ) (hb : ∀ i, b i ∈ HCSS.lieOf G) (hsp : ∀ X ∈ HCSS.lieOf G, ∃ r : Fin d → ℝ, X = ∑ i, r i • b i) (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ r : Fin d → ℝ, ∑ i, |r i| ≤ D * mnorm (∑ i, r i • b i)) (hexp : ∀ (r : Fin d → ℝ) (w : H), IsSmoothVec G π w → dRep π (∑ i, r i • b i) w = ∑ i, (r i : ℂ) • dRep π (b i) w) {v : H} (hv : IsSmoothVec G π v) (C : ℝ) (hC : 0 < C) (hbound : ∀ l : List (Fin d), ‖l.foldr (fun i w => dRep π (b i) w) v‖ ≤ C ^ (l.length + 1) * l.length.factorial), WordBound G π v := by sorry
