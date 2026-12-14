-- Prove2me | solution 1 for IspAudit.Section2.ell_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:57:55.653422+00:00
-- url     : https://prove2.me/submissions/8b2b0c6f-f7f3-4a4a-ac31-36deaa954fb2

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Algebra.Group.Embedding
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_c5.hex_15.Def_IspAudit_Section2_ell

open Polynomial Module
open scoped InnerProductSpace
open IspAudit.Section2 (ell)

-- Provenance: the audited artifact anthropics/formal-math, file Minimal/Blocks.lean,
-- at commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b (Apache-2.0).  The statement and
-- the proof body are the artifact's, transcribed verbatim; the changes are the
-- namespace, the prove2.me layout, and the re-proof of the helpers.
-- --
-- This file is the proof side of the card IspAudit.Section2.ell_nonneg: it imports no target, carries no
-- sorry, and every helper it uses is re-proved here.

namespace IspAudit.Section2.Sol_ell_nonneg

end IspAudit.Section2.Sol_ell_nonneg

theorem solution (p : ℂ[X]) : 0 ≤ ell p :=   Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
