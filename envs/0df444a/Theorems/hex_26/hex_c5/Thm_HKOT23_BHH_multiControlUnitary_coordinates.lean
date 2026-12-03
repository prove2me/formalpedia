-- Prove2me | Theorems.hex_26.hex_c5.Thm_HKOT23_BHH_multiControlUnitary_coordinates
-- name    : HKOT23.BHH.multiControlUnitary_coordinates
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:43.807123+00:00
-- url     : https://prove2.me/theorems/26c5c7da-90f8-52ef-89dc-c9ab526bb437
-- title:
--   Barenco block coordinates for a multiply controlled unitary
-- statement:
--   Let $n\in\mathbb N$ and $U\in\mathrm U(2)$. Separate a register of $n+2$ qubits into its target, borrowed control, and remaining control string $r\in\{0,1\}^n$ using the Barenco register equivalence. In these coordinates the $(n+1)$-controlled $U$ is block diagonal in $r$, with block
--   $$\begin{pmatrix}I_2&0\\0&V_r\end{pmatrix},\qquad V_r=\begin{cases}U,&r\text{ is all true},\\I_2,&\text{otherwise}.\end{cases}$$
--
--   This gives the exact register matrix needed for the controlled-gate recursion.
-- source:
--   Local Lean source: `Solutions/HKOT23BarencoRegisterCoordinates.lean`, lines 86–101 (module `Solutions.HKOT23BarencoRegisterCoordinates`). Circuit-construction support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2), using the exact controlled-gate and local-gate methods of Barenco et al. (https://arxiv.org/abs/quant-ph/9503016).

import Definitions.hex_d1.hex_3f.Def_HKOT23Verified_HKOT23BarencoRegisterCoordinates
import Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.multiControlUnitary_coordinates (n : ℕ) (U : Matrix.unitaryGroup Bool ℂ) :
    (HKOT23.BHH.multiControlUnitary (n+1) U).val.submatrix (HKOT23.BHH.barencoRegisterEquiv n).symm
      (HKOT23.BHH.barencoRegisterEquiv n).symm=
      HKOT23.BHH.blockDiagonalMatrix (fun r : Qubits n =>
        Matrix.fromBlocks (1:Matrix Bool Bool ℂ) 0 0 (if HKOT23.BHH.controlsTrue r then U.val else 1)) := by sorry
