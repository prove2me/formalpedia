-- Prove2me | Theorems.hex_00.hex_31.Thm_GlobalTheory_GaussInner_hasDerivAt_pairing
-- name    : GlobalTheory.GaussInner.hasDerivAt_pairing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:42:33.271464+00:00
-- url     : https://prove2.me/theorems/003118e3-da1b-58c2-8c10-2a761fcc202d
-- title:
--   Gauss Inner: has Deriv At pairing
-- statement:
--   The Gauss Inner construction uses the has Deriv At pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffXMulOfNotMem.lean#L151-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffXMulOfNotMem.lean#L151-L197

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
variable [Fintype σ]

theorem GlobalTheory.GaussInner.hasDerivAt_pairing (E E' : dil σ) (D D' : σ → dil σ)
    (h : ∀ l, IsPDer l E.1 (D l).1) (h' : ∀ l, IsPDer l E'.1 (D' l).1) :
    HasDerivAt (fun s : ℝ => ∑' α, term s E.1 E'.1 α) (∑ l, pr ht (D l) (D' l)) t := by sorry
