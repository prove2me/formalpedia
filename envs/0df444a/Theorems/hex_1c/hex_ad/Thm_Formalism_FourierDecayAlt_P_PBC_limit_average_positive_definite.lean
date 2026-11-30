-- Prove2me | Theorems.hex_1c.hex_ad.Thm_Formalism_FourierDecayAlt_P_PBC_limit_average_positive_definite
-- name    : Formalism.FourierDecayAlt.P.PBC.limit_average_positive_definite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:03:32.575282+00:00
-- url     : https://prove2.me/theorems/1cad3128-aef9-4828-b627-f7abd030f5c4
-- title:
--   PBC: limit average positive definite
-- statement:
--   The PBC construction uses the limit average positive definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCSplit.lean#L202-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCSplit.lean#L202-L249

import Definitions.hex_a5.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLim
import Definitions.hex_39.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
variable {Y : Finset H} {U P Q : Fin f → H × ℂ → H × ℂ → ℂ} {hat : Fin f → ℂ → H → H → ℂ}
variable (Λ : AddSubgroup (crystallineComparison.V f)) (LIM : (Λ → ℂ) → ℂ)

theorem Formalism.FourierDecayAlt.P.PBC.limit_average_positive_definite (hG : GermData Y U P Q hat) (κ : H → H → ℂ) (hκ : TB.PSDOn Y κ) (hL : crystallineComparison.IsMean LIM)
    (S : Finset (crystallineComparison.V f)) (hS : ∀ σ ∈ S, σ ∈ Λ) (c : crystallineComparison.V f → ℂ) :
    0 ≤ (∑ σ ∈ S, ∑ σ' ∈ S, A0 Λ LIM Y κ U P Q (σ - σ') * c σ * conj (c σ')).re := by sorry
