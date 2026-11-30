-- Prove2me | Theorems.hex_07.hex_d7.Thm_GlobalTheory_FockParseval_inner_unitMono
-- name    : GlobalTheory.FockParseval.inner_unitMono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:29:17.964889+00:00
-- url     : https://prove2.me/theorems/07d79bca-9ca4-55f7-b2fa-44829168d8cc
-- title:
--   Fock Parseval: inner unit Mono
-- statement:
--   The Fock Parseval construction uses the inner unit Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OrthonormalUnitMono.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OrthonormalUnitMono.lean#L53-L57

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

theorem GlobalTheory.FockParseval.inner_unitMono {F : Fock σ} {v : F.H} {E : MvPowerSeries σ ℂ} (h : HasCoeff F v E) (α : σ →₀ ℕ) :
    inner ℂ (unitMono F α) v = wt α * MvPowerSeries.coeff α E := by sorry
