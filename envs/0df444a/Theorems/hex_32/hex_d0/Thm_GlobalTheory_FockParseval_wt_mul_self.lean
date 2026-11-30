-- Prove2me | Theorems.hex_32.hex_d0.Thm_GlobalTheory_FockParseval_wt_mul_self
-- name    : GlobalTheory.FockParseval.wt_mul_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:44:23.83766+00:00
-- url     : https://prove2.me/theorems/32d034cc-9240-53c6-9501-671b1a486130
-- title:
--   Fock Parseval: wt mul self
-- statement:
--   The Fock Parseval construction uses the wt mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OrthonormalUnitMono.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OrthonormalUnitMono.lean#L24-L25

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_8f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalUnitMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FockParseval
open MvPolynomial GlobalTheory.FockSeq
variable {σ : Type} [DecidableEq σ]
omit [DecidableEq σ]

theorem GlobalTheory.FockParseval.wt_mul_self (α : σ →₀ ℕ) : wt α * wt α = (mfact α : ℕ) := by sorry
