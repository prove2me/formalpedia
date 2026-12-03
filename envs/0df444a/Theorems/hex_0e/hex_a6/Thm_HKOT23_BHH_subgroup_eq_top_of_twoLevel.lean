-- Prove2me | Theorems.hex_0e.hex_a6.Thm_HKOT23_BHH_subgroup_eq_top_of_twoLevel
-- name    : HKOT23.BHH.subgroup_eq_top_of_twoLevel
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:09.618629+00:00
-- url     : https://prove2.me/theorems/0ea6d273-a897-59c4-b93a-80d4d700ea47
-- title:
--   Two-level rotations generate the full finite-dimensional unitary group
-- statement:
--   Let $A$ be a finite set with at least two elements, and let $K\le\mathrm U(\mathbb C^A)$. Suppose that for every two distinct coordinate vectors and every $2\times2$ unitary matrix, $K$ contains the operator acting by that matrix on their span and as the identity on the other coordinates. Then
--   $$K=\mathrm U(\mathbb C^A).$$
--   The hypothesis is the property $\operatorname{HasTwoLevelRotations}(K)$.
--
--   Finite column elimination proves the result, turning exact realization of two-level operators into full unitary generation.
-- source:
--   Local proved source: [Solutions/HKOT23ReckElimination.lean, lines 71–87](/home/krivi/internship/lean/Solutions/HKOT23ReckElimination.lean:71) (source module Solutions.HKOT23ReckElimination). Barenco et al., Elementary gates for quantum computation, https://arxiv.org/abs/quant-ph/9503016; local exact-generation support for BHH16 Lemma 17 and HKOT23 Appendix C.

import Definitions.hex_dd.hex_0f.Def_HKOT23Verified_HKOT23TwoLevelElimination
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_5b.hex_1d.Thm_HKOT23_BHH_fix_finite_columns
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.subgroup_eq_top_of_twoLevel {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (K : Subgroup (Matrix.unitaryGroup α ℂ)) (hK : HKOT23.BHH.HasTwoLevelRotations K) : K=⊤ := by sorry
