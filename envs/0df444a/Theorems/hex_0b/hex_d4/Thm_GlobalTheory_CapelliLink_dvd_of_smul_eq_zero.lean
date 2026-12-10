-- Prove2me | Theorems.hex_0b.hex_d4.Thm_GlobalTheory_CapelliLink_dvd_of_smul_eq_zero
-- name    : GlobalTheory.CapelliLink.dvd_of_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:00:28.489188+00:00
-- url     : https://prove2.me/theorems/0bd436b0-2620-5688-bf51-61f903041ec8
-- title:
--   Capelli Link: dvd of smul eq zero
-- statement:
--   The Capelli Link construction uses the dvd of smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimpleModuleLinkageDualWeylLatticeReduction.lean#L124-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimpleModuleLinkageDualWeylLatticeReduction.lean#L124-L137

import Mathlib
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LiftFrameEmbeddingBase
import Definitions.hex_f1.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjectorStatement
import Definitions.hex_6b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalPol
import Definitions.hex_9a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationOperatorFormulaGroupAndProjectorsStatement
import Definitions.hex_ec.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliCoeffDualWeylEqCoeffProdStatement
import Definitions.hex_12.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimpleModuleLinkageDualWeylLatticeReduction
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CapelliLink
open Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame Formalism.CohomologicalDescent.LD

theorem GlobalTheory.CapelliLink.dvd_of_smul_eq_zero {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {V : Type}
    [AddCommGroup V] [Module O V] {ϖ : O} (hϖ : Irreducible ϖ) (d : O) (y : V)
    (hne : (Submodule.Quotient.mk y : V ⧸ (Ideal.span {ϖ} • ⊤ : Submodule O V)) ≠ 0)
    (h0 : d • (Submodule.Quotient.mk y : V ⧸ (Ideal.span {ϖ} • ⊤ : Submodule O V)) = 0) : ϖ ∣ d := by sorry
