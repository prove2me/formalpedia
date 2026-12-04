-- Prove2me | Theorems.hex_0b.hex_3c.Thm_PositivityTheory_UnitaryDecomposition_DecA_kOp_io
-- name    : PositivityTheory.UnitaryDecomposition.DecA.kOp_io
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T17:28:26.859851+00:00
-- url     : https://prove2.me/theorems/0b3cdf72-c81b-51bf-8360-0e2ff20472e3
-- title:
--   Dec A: k Op io
-- statement:
--   The Dec A construction uses the k Op io property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/CasApply.lean#L98-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/CasApply.lean#L98-L114

import Definitions.hex_8c.hex_0e.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckermanGapSmall
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Definitions.hex_a8.hex_aa.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_CasApply
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_a4.hex_b3.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_shift
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace Classical
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.DecA
open CompanionTheory.Zuck BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (IsHCParam)
open PI.ZuckTensor (GapAtLeast)
variable {t : ∀ n : ℕ, (Fin n → Bool) → ℝ} {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}

theorem PositivityTheory.UnitaryDecomposition.DecA.kOp_io {μ : Fin (2 * r + k + 1) → ℝ} {U T : URep k r} (hk : 1 ≤ k) (hU : U.R.IsDS ε μ) (s : Fin (2 * r + k + 1))
    (hT : T.R.IsDS ε (shift true μ s)) (i : M (one T) →ₗ[ℂ] M (vr k r true, U)) (hi : IsHom (one T) (vr k r true, U) i)
    (y : M (one T)) : kOp U (i y) = ((μ s : ℂ) + (((2 * r + k + 1 : ℕ) : ℂ) - 1) / 2) • i y := by sorry
