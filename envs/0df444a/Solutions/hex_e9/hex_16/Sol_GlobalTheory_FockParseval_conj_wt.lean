-- Prove2me | solution 1 for GlobalTheory.FockParseval.conj_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:53:57.508281+00:00
-- url     : https://prove2.me/submissions/5aae164b-86a9-47b7-bbed-04b0cc4139bd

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
namespace GlobalTheory.FockParseval
theorem _root_.solution (α : σ →₀ ℕ) : (starRingEnd ℂ) (wt α) = wt α := Complex.conj_ofReal _
end GlobalTheory.FockParseval
