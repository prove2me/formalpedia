-- Prove2me | Theorems.hex_20.hex_41.Thm_HKOT23_BHH_multiControlUnitary_recursion
-- name    : HKOT23.BHH.multiControlUnitary_recursion
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:29.929739+00:00
-- url     : https://prove2.me/theorems/20418c95-37d8-5080-acab-62a538194872
-- title:
--   Barenco recursion for a multiply controlled unitary
-- statement:
--   Let $n\in\mathbb N$ and let $U,V\in\mathrm U(2)$ satisfy $V^2=U$. On $n+2$ wires, let $A$ be the $n$-controlled $V$ embedded by skipping wire $1$, let $F$ be the $n$-controlled Pauli $X$ embedded by skipping target wire $0$, and let $B(V)$ be the controlled $V$ from borrowed control wire $1$ to target wire $0$. Then
--   $$C^{n+1}(U)=A\,F\,B(V^{-1})\,F\,B(V).$$
--
--   The product order is the matrix order displayed. This proves Barenco's exact recursion for the concrete register embeddings.
-- source:
--   Local Lean source: `Solutions/HKOT23BarencoRegisterRecursion.lean`, lines 10–53 (module `Solutions.HKOT23BarencoRegisterRecursion`). Circuit-construction support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2), using the exact controlled-gate and local-gate methods of Barenco et al. (https://arxiv.org/abs/quant-ph/9503016).

import Definitions.hex_d1.hex_3f.Def_HKOT23Verified_HKOT23BarencoRegisterCoordinates
import Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_6a.hex_1a.Thm_HKOT23_BHH_borrowedControlUnitary_coordinates
import Theorems.hex_9b.hex_ba.Thm_HKOT23_BHH_borrowedFlip_coordinates
import Theorems.hex_26.hex_c5.Thm_HKOT23_BHH_multiControlUnitary_coordinates
import Theorems.hex_a5.hex_42.Thm_HKOT23_BHH_skipBorrowedControl_coordinates
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.multiControlUnitary_recursion (n : ℕ) (U V : Matrix.unitaryGroup Bool ℂ)
    (hV : V*V=U) :
    HKOT23.BHH.multiControlUnitary (n+1) U=
      HKOT23.BHH.registerEmbeddingHom (Fin.succAboveEmb (1:Fin (n+2))) (HKOT23.BHH.multiControlUnitary n V)*
        HKOT23.BHH.registerEmbeddingHom (Fin.succAboveEmb (0:Fin (n+2)))
          (HKOT23.BHH.multiControlUnitary n ⟨pauliX,pauliX_mem_unitaryGroup⟩)*
        HKOT23.BHH.borrowedControlUnitary n V⁻¹*
        HKOT23.BHH.registerEmbeddingHom (Fin.succAboveEmb (0:Fin (n+2)))
          (HKOT23.BHH.multiControlUnitary n ⟨pauliX,pauliX_mem_unitaryGroup⟩)*
        HKOT23.BHH.borrowedControlUnitary n V := by sorry
