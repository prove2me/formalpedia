-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.Model.pLie_inr_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:55.324656+00:00
-- url     : https://prove2.me/submissions/5be06b9d-b7e2-4b1c-bd94-b619b82ef4ed

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.Model
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.Model
theorem _root_.solution {j : ℕ} (hj : j ≤ N) (τ : Ψ) : (pLie j 0 (Sum.inr τ) : RP Ψ N) = C ((N : ℝ) - j) := by
  simp only [pLie, pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (fun i : Fin N => (i : ℕ) < j)
  rw [Fin.card_filter_val_lt, min_eq_right hj] at h
  simp only [not_lt, Finset.card_univ, Fintype.card_fin] at h
  have : (Finset.univ.filter (fun i : Fin N => j ≤ (i : ℕ))).card = N - j := by omega
  rw [this, ← Nat.cast_sub hj]
  simp
end GlobalTheory.CompanionTheory.Ar.Top.Model
