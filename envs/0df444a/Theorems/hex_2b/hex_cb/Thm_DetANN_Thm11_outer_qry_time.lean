-- Prove2me | Theorems.hex_2b.hex_cb.Thm_DetANN_Thm11_outer_qry_time
-- name    : DetANN.Thm11.outer_qry_time
-- status  : Proved
-- author  : @milia
-- created : 2026-11-28T14:46:16.635318+00:00
-- url     : https://prove2.me/theorems/2bcbf881-4cc0-532e-8427-9fc49f77b1cf
-- title:
--   Theorem 1.1, outer query: the time arithmetic
-- statement:
--   For all natural numbers $c_0,n_3,C_p$ there are constants $C_q,K_q$ with the following property. Let $1\le d\le n$ with $n\ge2$, let $k$ satisfy $2^k<2d$, let $P:[n]\to\mathbb R^d$, $\varepsilon\in(0,1)$ and $0\le C_0\le2c_0+1$. Write $L=\mathrm{annReps}(C_0,k,P,\varepsilon)$, $\ell=\mathrm{walkLen}\,\varepsilon$ (definition `DetANN_Construction`), $\mathrm{TE}(L,k)=82\,L\,2^k(1+k)$ (definition `DetANN_Thm11_PreAux`) and $T_q=\mathrm{innerQT}(C_p,C_0,k,P,\varepsilon)$ (definition `DetANN_Thm11_Stored`). Then
--   $$8d+2\,\mathrm{TE}(L,k)+38+2^k\big(16^\ell(7L+10)+2n_3+2\lfloor T_q\rfloor+11d+23\big)\;\le\;C_q\big(d^2+d\,\varepsilon^{-K_q}(1+\log n)^{K_q}\big).$$
--
--   The left side is the step count of the outer query program: the head, then $2^k$ windows (copying $16^\ell L$ coordinates, one inner query, the distance of the candidate), then the final steps. The statement is pure arithmetic. It uses $L\le C\,\varepsilon^{-4}\log n$ (from $C_0\le2c_0+1$ and $p_0=O(\log n)$), $16^\ell\le16(200/\varepsilon)^{24}$, $2^k<2d$ and $1+k\le2(1+\log n)$; it holds with $K_q=58$.
-- source:
--   Original, written for the mission 'Deterministic Approximate Nearest Neighbors in High Dimensions' for the machine part of DetANN.theorem_1_1 (Feng, Indyk, STOC 2027 submission, Theorem 1.1, p.2; the construction of §7.4, p.19). The machine is PNormReg (definition PNormReg_Machine) with the conventions of DetANN_DataStructure.

import Mathlib
import Definitions.hex_e8.hex_39.Def_DetANN_Thm11_PreAux
import Definitions.hex_91.hex_af.Def_DetANN_Thm11_OuterProg
import Definitions.hex_e9.hex_ff.Def_DetANN_HPIMBSP
import Definitions.hex_5e.hex_d0.Def_PNormReg_Machine
import Definitions.hex_35.hex_c6.Def_PNormRegLib_Exec
import Definitions.hex_6d.hex_cd.Def_DetANN_DataStructure
import Definitions.hex_d9.hex_07.Def_DetANN_HPIMLayout
import Definitions.hex_85.hex_85.Def_DetANN_HPIMWF
import Definitions.hex_fe.hex_c4.Def_PNormRegLib_Reloc
import Definitions.hex_5f.hex_5d.Def_DetANN_HPIMPreBlocks
import Definitions.hex_40.hex_f6.Def_DetANN_HPIMBalProg
import Definitions.hex_03.hex_8d.Def_DetANN_Supplement_EvProg
import Definitions.hex_8c.hex_1e.Def_DetANN_Supplement_PreProg
import Definitions.hex_82.hex_18.Def_DetANN_SignChoice
import Definitions.hex_e5.hex_63.Def_DetANN_Supplement_PreDedup
import Definitions.hex_b4.hex_07.Def_DetANN_Supplement_BlockConstruction
import Definitions.hex_23.hex_23.Def_DetANN_BalancedBlocks
import Definitions.hex_1e.hex_05.Def_PNormRegLib_AddressBound
import Definitions.hex_0a.hex_d9.Def_PNormRegLib_Simulation
import Definitions.hex_7b.hex_b3.Def_DetANN_Sylvester
import Definitions.hex_6a.hex_42.Def_DetANN_SignedBlocks
import Definitions.hex_f3.hex_35.Def_DetANN_Construction
import Definitions.hex_1d.hex_6f.Def_DetANN_Thm11_Stored
import Definitions.hex_ec.hex_3d.Def_DetANN_Thm11_Split
import Definitions.hex_99.hex_b0.Def_DetANN_MGG
import Definitions.hex_71.hex_73.Def_DetANN_Multigraph
import Definitions.hex_b1.hex_94.Def_DetANN_Supplement_Greedy

namespace DetANN.Thm11

open DetANN

/-- **The outer query, time arithmetic.** The step count of the outer query program is at most
`Cq (d² + d ε^{−Kq} (1 + log n)^{Kq})`, for constants depending only on `c0`, `n3`, `Cp`, whenever
`0 ≤ C₀ ≤ 2 c0 + 1`. -/
theorem outer_qry_time (c0 n3 Cp : ℕ) : ∃ Cq Kq : ℕ, ∀ d n k : ℕ, 1 ≤ d → d ≤ n → 2 ≤ n → 2 ^ k < 2 * d →
    ∀ (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ), 0 < ε → ε < 1 → ∀ C₀ : ℝ, 0 ≤ C₀ → C₀ ≤ 2 * c0 + 1 →
      ((8 * d + 2 * TE (annReps C₀ k P ε) k + 38 + 2 ^ k * (16 ^ walkLen ε * (7 * annReps C₀ k P ε + 10) +
          2 * n3 + 2 * ⌊innerQT Cp C₀ k P ε⌋₊ + 11 * d + 23) : ℕ) : ℝ) ≤
        (Cq : ℝ) * ((d : ℝ) ^ 2 + d * ε⁻¹ ^ Kq * (1 + Real.log n) ^ Kq) := by
  sorry

end DetANN.Thm11
