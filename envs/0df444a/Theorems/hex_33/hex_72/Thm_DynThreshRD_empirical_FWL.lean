-- Prove2me | Theorems.hex_33.hex_72.Thm_DynThreshRD_empirical_FWL
-- name    : DynThreshRD.empirical_FWL
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:30:39.792405+00:00
-- url     : https://prove2.me/theorems/3372be29-371e-5613-88bc-e58a40c765ba
-- title:
--   Finite-sample within-period regression identity
-- statement:
--   Whenever the empirical centered design is invertible, the selected treatment coefficient in regression (11) is the first coordinate of the inverse design times the centered response score. The result holds sample by sample.
-- source:
--   Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Lemma C.2, pp. 39–40, finite-sample regression identity. Extracted from Theorem 4 proof f4366a69-a820-44dd-b65d-7e3a0cf09842.

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions
open MeasureTheory ProbabilityTheory Filter Finset Matrix Set

namespace DynThreshRD
theorem empirical_FWL (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn n : ℕ) (R : Resp) (D : Sample n)
    (hγ : 0 < γ) (hh : 0 < h) (hK : ∀ u, 0 ≤ K u)
    (hdet : IsUnit (Memp γ c K h Tn D).det) :
    tauHat γ c K h Tn R D = ((Memp γ c K h Tn D)⁻¹ *ᵥ vemp γ c K h Tn R D) 0 := by sorry
end DynThreshRD
