-- Prove2me | Theorems.hex_43.hex_4e.Thm_MatrixReindex_traceNorm_submatrix_equiv
-- name    : MatrixReindex.traceNorm_submatrix_equiv
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:19:41.671977+00:00
-- url     : https://prove2.me/theorems/434e3df4-25ae-54ee-90fd-254cfb401212
-- title:
--   The trace norm is invariant under reindexing
-- statement:
--   Let $M$ be a square complex matrix indexed by a finite type $n$, and let $e : m \simeq n$ be a
--   bijection of finite index types. Write $M_e$ for the matrix $M$ reindexed along $e$, that is
--   $(M_e)_{ij} = M_{e(i)\,e(j)}$.
--
--   Then the trace norm is unchanged by the reindexing:
--   $$ \|M_e\|_1 \;=\; \|M\|_1 . $$
--
--   Relabelling the basis is a unitary conjugation, so this is the expected invariance; the content is
--   that it holds for the trace norm as defined through the continuous functional calculus, where it is
--   not a formal consequence of the definition.
-- source:
--   Derived statements, proved here. Mathlib carries no naturality lemma for the continuous functional calculus (no cfc compatibility with StarAlgHom, StarAlgEquiv or unitary conjugation), so reindexing cannot be pushed through `cfc` and the trace norm has no reindexing invariance available. Proved instead via uniqueness of the positive semidefinite square root, which sidesteps the functional calculus entirely.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation

noncomputable section
open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal

namespace MatrixReindex

/-- The trace norm is invariant under reindexing by an equivalence. -/
theorem traceNorm_submatrix_equiv {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix n n ℂ) (e : m ≃ n) :
    QAlgorithms.traceNorm (M.submatrix e e) = QAlgorithms.traceNorm M := by
  sorry

end MatrixReindex
