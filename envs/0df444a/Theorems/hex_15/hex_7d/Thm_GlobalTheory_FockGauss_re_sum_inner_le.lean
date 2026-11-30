-- Prove2me | Theorems.hex_15.hex_7d.Thm_GlobalTheory_FockGauss_re_sum_inner_le
-- name    : GlobalTheory.FockGauss.re_sum_inner_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:27:11.088158+00:00
-- url     : https://prove2.me/theorems/157d87ee-9010-5488-9f8f-8343007da5d7
-- title:
--   Fock Gauss: re sum inner le
-- statement:
--   The Fock Gauss construction uses the re sum inner le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean#L33-L43

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_14.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockExistsUniqueGaussianVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix MvPolynomial Filter Topology
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.FockGauss

theorem GlobalTheory.FockGauss.re_sum_inner_le {n H : Type} [Fintype n] [DecidableEq n] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M : Matrix n n ℂ} {r : ℝ} (hM : ((r : ℂ) • (1 : Matrix n n ℂ) - M).PosSemidef) (u : n → H) :
    (∑ k, ∑ l, M k l * inner ℂ (u k) (u l)).re ≤ r * ∑ k, ‖u k‖ ^ 2 := by sorry
