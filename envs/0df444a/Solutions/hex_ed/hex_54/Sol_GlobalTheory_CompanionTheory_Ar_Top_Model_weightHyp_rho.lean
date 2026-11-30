-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.Model.weightHyp_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:57:02.143262+00:00
-- url     : https://prove2.me/submissions/49a0c98e-a95f-4b37-9ac6-a91a18719069

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Theorems.hex_47.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Top_Model_rho_regDominant
import Theorems.hex_fa.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Top_Model_gap_rho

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
theorem _root_.solution {j : ℕ} (h1 : 1 ≤ j) (h2 : j < N) : WeightHyp j (rhoWt : Wt Ψ N) 1 := by
  refine ⟨one_pos, rho_regDominant, fun τ => (gap_rho h1 h2 τ).ge, fun τ a b _ hab => ?_⟩
  simp only [rhoWt]
  have hne : ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) ≠ 0 := by
    intro h; apply hab; apply Fin.ext; omega
  have h := Int.one_le_abs hne
  have e : ((N : ℝ) - 1 - ((a : ℕ) : ℝ)) - ((N : ℝ) - 1 - ((b : ℕ) : ℝ)) =
      ((((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [e]; exact_mod_cast h
end GlobalTheory.CompanionTheory.Ar.Top.Model
