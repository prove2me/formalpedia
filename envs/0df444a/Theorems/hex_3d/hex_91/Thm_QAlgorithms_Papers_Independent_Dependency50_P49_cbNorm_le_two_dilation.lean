-- Prove2me | Theorems.hex_3d.hex_91.Thm_QAlgorithms_Papers_Independent_Dependency50_P49_cbNorm_le_two_dilation
-- name    : QAlgorithms.Papers.Independent.Dependency50.P49.cbNorm_le_two_dilation
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-10T17:31:58.815381+00:00
-- url     : https://prove2.me/theorems/3d919c5d-88d1-5f45-9405-b0b21b29a184
-- title:
--   cb norm bounded by twice common dilation distance, P49 defs
-- statement:
--   Let $T_1,T_2$ be unital completely positive Heisenberg channels and let $V_1,V_2$ be Stinespring isometries for their Schroedinger duals $\mathrm{traceDual}(T_i)$ into a common finite environment (P71 sense). Then the P50 completely bounded norm at $p=\top$ (supremum over all finite ancillas of the operator norm of the amplification) of $T_1-T_2$ is at most twice the operator norm of $V_1-V_2$. This is the elementary direction of KSW continuity: amplifying the identity $T_i(X)=V_i^\ast(X\otimes I)V_i$ (Heisenberg form of the P71 dilation of the trace dual) and using $\|V_i\|=1$ gives $\|(T_1-T_2)\text{ amplified}\|\le(\|V_1\|+\|V_2\|)\|V_1-V_2\|=2\|V_1-V_2\|$ for every ancilla, hence for the supremum.
-- source:
--   Kretschmann, Schlingemann, Werner, arXiv:quant-ph/0605009v1, proof of Theorem 1, the estimate $\|T_1-T_2\|_{cb}\le 2\min_{V_1,V_2}\|V_1-V_2\|$, pp.5-6.

import Definitions.hex_93.hex_69.Def_QAlgorithms_Papers_Independent_Dependency50_P49
noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder Kronecker Topology ENNReal
open Filter
open QAlgorithms.Papers.Independent.Information100.P75 (Mat)
open QAlgorithms.Papers.Independent.Information100.P30 (MatrixMap)
open QAlgorithms.Papers.Independent.Information100.P50 (coefficientMap)
open QAlgorithms.Papers.Independent.Information100.P08 (maximallyMixed)
namespace QAlgorithms.Papers.Independent.Dependency50.P49
attribute [local instance] Classical.propDecidable
attribute [local instance] Classical.decEq

theorem cbNorm_le_two_dilation {a b e : ℕ} (he : 0 < e)
    (T1 T2 : MatrixMap (Fin b) (Fin a))
    (hT1 : IsQuantumChannel T1) (hT2 : IsQuantumChannel T2)
    (V1 V2 : Matrix (Fin b × Fin e) (Fin a) ℂ)
    (hV1 : QAlgorithms.Papers.Independent.Information100.P71.IsStinespring (traceDual T1) V1)
    (hV2 : QAlgorithms.Papers.Independent.Information100.P71.IsStinespring (traceDual T2) V2) :
    QAlgorithms.Papers.Independent.Information100.P50.cbNorm (⊤ : ℝ≥0∞) (T1 - T2) ≤ 2 * specNorm (V1 - V2) := by sorry
end QAlgorithms.Papers.Independent.Dependency50.P49
end
