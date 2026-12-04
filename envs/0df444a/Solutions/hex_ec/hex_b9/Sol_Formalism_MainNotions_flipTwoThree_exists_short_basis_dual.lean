-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.exists_short_basis_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:11:20.872144+00:00
-- url     : https://prove2.me/submissions/45731171-cf65-41b5-a5b3-2a310614f043

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_c3.hex_7e.Thm_Formalism_MainNotions_flipTwoThree_trace_form_lower_bound_dual
import Theorems.hex_11.hex_4b.Thm_Formalism_MainNotions_flipTwoThree_dualSub_toIntSubmodule_fg_of_isLattice
import Theorems.hex_ea.hex_c7.Thm_Formalism_MainNotions_flipTwoThree_exists_short_basis_of_dual_lower
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Module NumberField Formalism.BasicNotions
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (hT : PI.TransferenceMinima) (S : HSpace E)
    (hpos : ∀ (τ : E →+* ℂ) (x : S.V), x ≠ 0 → ∃ c : ℝ, 0 < c ∧ τ (S.hT x x) = (c : ℂ))
    (L : Submodule (𝓞 E) S.V) (hL : Submodule.IsLattice E L) (hint : ∀ x ∈ L, x ∈ dualSub S L)
    (hrk : 0 < S.rank) :
    ∃ y : Fin S.rank → S.V, (∀ a, y a ∈ dualSub S L) ∧ LinearIndependent E y ∧
      ∀ a, ((Algebra.trace ℚ E (S.hT (y a) (y a)) : ℚ) : ℝ) ≤
        (finrank ℚ E : ℝ) * (S.rank : ℝ) ^ 2 * (|(discr E : ℝ)| ^ ((1 : ℝ) / (finrank ℚ E : ℝ))) ^ 2 := by
  have hn0 : (0 : ℝ) < (finrank ℚ E : ℝ) := by exact_mod_cast finrank_pos
  have hr0 : 0 < |(discr E : ℝ)| ^ ((1 : ℝ) / (finrank ℚ E : ℝ)) :=
    Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero E))) _
  obtain ⟨y, h1, h2, h3⟩ := exists_short_basis_of_dual_lower hT S hpos (dualSub S L) (dualSub_toIntSubmodule_fg_of_isLattice S L hL) L hL hint hrk
    ((finrank ℚ E : ℝ) / (|(discr E : ℝ)| ^ ((1 : ℝ) / (finrank ℚ E : ℝ))) ^ 2) (by positivity)
    (fun x hx hz => trace_form_lower_bound_dual S hpos L hint x hx hz)
  refine ⟨y, h1, h2, fun a => (h3 a).trans_eq ?_⟩
  field_simp
end Formalism.MainNotions.flipTwoThree
