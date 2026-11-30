-- Prove2me | Theorems.hex_11.hex_48.Thm_GlobalTheory_ZM_FormsFamily_finrank_range_ev_add_dimDeg
-- name    : GlobalTheory.ZM.FormsFamily.finrank_range_ev_add_dimDeg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:10:07.353793+00:00
-- url     : https://prove2.me/theorems/114822d4-973a-5693-9a48-4ccb014459a7
-- title:
--   Forms Family: finrank range ev add dim Deg
-- statement:
--   The Forms Family construction uses the finrank range ev add dim Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L193-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L193-L200

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]

theorem GlobalTheory.ZM.FormsFamily.finrank_range_ev_add_dimDeg [Finite σ] [Finite Hh] (K : Type) [Field K] [Algebra R K] (d : ℕ)
    (p : Hh → σ → R) :
    finrank K (LinearMap.range ((ev d p).baseChange K)) + dimDeg (vanIdeal d fun h i => algebraMap R K (p h i)) d =
      Nat.card {m : σ →₀ ℕ | m.degree = d} := by sorry
