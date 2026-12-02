-- Prove2me | Theorems.hex_31.hex_fa.Thm_GlobalTheory_GaussInner_IsPDer_coeff_X_mul
-- name    : GlobalTheory.GaussInner.IsPDer.coeff_X_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:46:22.546054+00:00
-- url     : https://prove2.me/theorems/31fa0241-5d75-5558-8777-0ee7117ba9cb
-- title:
--   Is PDer: coeff X mul
-- statement:
--   The Is PDer construction uses the coeff X mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffXMulOfNotMem.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffXMulOfNotMem.lean#L124-L129

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianVectorAnnihilatorEquations
import Definitions.hex_d3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitDetOneSubConjTransposeMulContractions
import Definitions.hex_f2.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffXMulOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPowerSeries GlobalTheory.FockSeq
open GlobalTheory GlobalTheory.GaussInner
variable {σ : Type} [DecidableEq σ]
variable {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)

theorem GlobalTheory.GaussInner.IsPDer.coeff_X_mul {l : σ} {E D : MvPowerSeries σ ℂ} (h : IsPDer l E D) (α : σ →₀ ℕ) :
    coeff α (X l * D) = (α l : ℂ) * coeff α E := by sorry
