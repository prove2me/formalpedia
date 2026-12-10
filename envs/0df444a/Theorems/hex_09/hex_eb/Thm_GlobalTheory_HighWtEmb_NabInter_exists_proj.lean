-- Prove2me | Theorems.hex_09.hex_eb.Thm_GlobalTheory_HighWtEmb_NabInter_exists_proj
-- name    : GlobalTheory.HighWtEmb.NabInter.exists_proj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T13:25:13.833648+00:00
-- url     : https://prove2.me/theorems/09eb3b2f-3af7-50c6-9f60-866d9a6f9026
-- title:
--   Nab Inter: exists proj
-- statement:
--   The Nab Inter construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualWeylProductSpanOfFactorwiseDualWeyl.lean#L131-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualWeylProductSpanOfFactorwiseDualWeyl.lean#L131-L136

import Mathlib
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_b1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDualWeylProductSpanOfFactorwiseDualWeyl
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.HighWtEmb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HighWtEmb GlobalTheory.HighWtEmb.NabInter
variable {k : Type} [Field k]

theorem GlobalTheory.HighWtEmb.NabInter.exists_proj {M : Type} [AddCommGroup M] [Module k M] (D : Submodule k M) :
    ∃ π : M →ₗ[k] M, (∀ f, π f ∈ D) ∧ ∀ f ∈ D, π f = f := by sorry
