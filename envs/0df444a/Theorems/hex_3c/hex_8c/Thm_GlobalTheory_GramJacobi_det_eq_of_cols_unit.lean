-- Prove2me | Theorems.hex_3c.hex_8c.Thm_GlobalTheory_GramJacobi_det_eq_of_cols_unit
-- name    : GlobalTheory.GramJacobi.det_eq_of_cols_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:42:58.462143+00:00
-- url     : https://prove2.me/theorems/3c8cc3d7-e981-56a6-9588-2eb72fadde5b
-- title:
--   Gram Jacobi: det eq of cols unit
-- statement:
--   The Gram Jacobi construction uses the det eq of cols unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetEqOfColsUnit.lean#L10-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetEqOfColsUnit.lean#L10-L28

import Mathlib
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_fd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetEqOfColsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.Chamber GlobalTheory.AdelicU GlobalTheory.TruncKer GlobalTheory.Orb
open Finset
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GramJacobi

theorem GlobalTheory.GramJacobi.det_eq_of_cols_unit {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (p : n → Prop) [DecidablePred p]
    (h : ∀ i j, ¬ p j → M i j = (1 : Matrix n n R) i j) :
    M.det = (M.toSquareBlockProp p).det := by sorry
