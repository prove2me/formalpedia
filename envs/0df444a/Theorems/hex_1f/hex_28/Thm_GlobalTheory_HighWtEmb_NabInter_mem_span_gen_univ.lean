-- Prove2me | Theorems.hex_1f.hex_28.Thm_GlobalTheory_HighWtEmb_NabInter_mem_span_gen_univ
-- name    : GlobalTheory.HighWtEmb.NabInter.mem_span_gen_univ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T13:26:25.251132+00:00
-- url     : https://prove2.me/theorems/1f28c85d-678a-5f09-8df0-66bef3b43d79
-- title:
--   Nab Inter: mem span gen univ
-- statement:
--   The Nab Inter construction uses the mem span gen univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualWeylProductSpanOfFactorwiseDualWeyl.lean#L276-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualWeylProductSpanOfFactorwiseDualWeyl.lean#L276-L294

import Mathlib
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_b1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDualWeylProductSpanOfFactorwiseDualWeyl
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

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
variable (N : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.HighWtEmb.NabInter.mem_span_gen_univ (D : ι → Submodule k (MvPolynomial (Fin N × Fin N) k)) (P : MvPolynomial (BVar N ι) k)
    (h : ∀ τ β, coeff β (Ψ N τ P) ∈ D τ) : P ∈ Submodule.span k (gen N D Finset.univ) := by sorry
