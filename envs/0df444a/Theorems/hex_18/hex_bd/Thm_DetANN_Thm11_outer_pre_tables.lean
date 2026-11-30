-- Prove2me | Theorems.hex_18.hex_bd.Thm_DetANN_Thm11_outer_pre_tables
-- name    : DetANN.Thm11.outer_pre_tables
-- status  : Proved
-- author  : @milia
-- created : 2026-11-28T10:08:13.144771+00:00
-- url     : https://prove2.me/theorems/18bd3db5-b227-45f7-b7be-f769a38612d7
-- title:
--   Theorem 1.1, outer preprocessing: parameters, row table, neighbour table and walk table
-- statement:
--   Let $Q$ be any program that contains $\mathrm{outerPreMain}(c_0,C_b,K,C_p,X_3)$ (definition `DetANN_Thm11_OuterProg`) at offset $0$ (`Embeds`). From pc $0$ on the input layout of $n\ge2$ points in dimension $d$ with parameter $\varepsilon>0$, the program reaches pc $408$ within an explicit time $O\big(n+d'^2+d'\,16^\ell\ell\big)$, $\ell=\mathrm{walkLen}\,\varepsilon$. It has computed $d'=2^{\lceil\log_2 d\rceil}$, $\ell$, $16^\ell$, $\varepsilon^2/10^6$ and $\varepsilon/100$, written the row bases $1+id$ at $64+i$, and, in a table at $w_B\ge64+n$, the endpoints of all $16^\ell$ walks of length $\ell$ in the Lemma 7.1 graph from every vertex $v<d'$ (`AllW`). Real cells are unchanged and integer cells change only in $[64,w_B+d'16^\ell)$.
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

namespace DetANN.HPIM
end DetANN.HPIM
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

/-- **Phases A1–A4.** -/
lemma outer_pre_tables (n d : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) (s : State) (hpc : s.core.pc = 0)
    (hh : s.halted = false) (hp0 : s.core.ptrs 0 = 0) (hi0 : s.integerMemory 0 = n)
    (hi1 : s.integerMemory 1 = d) (hm0 : s.core.mem 0 = ε) :
    ∃ (u : ℕ) (wB : ℤ), u ≤ 60 + 11 * Nat.clog 2 d + 12 * walkLen ε +
        (18 + 6 * n + 2 ^ (Nat.clog 2 d / 2) * (4 * 2 ^ (Nat.clog 2 d / 2) + 14) + 4 * 2 ^ Nat.clog 2 d) +
        (6 + 2 ^ (Nat.clog 2 d / 2) * (5 + 2 ^ (Nat.clog 2 d / 2) * (5 + (Nat.clog 2 d % 2 + 1) * 420))) +
        (6 + 2 ^ Nat.clog 2 d * (9 + 5 * walkLen ε + 16 ^ walkLen ε * (10 + 18 * walkLen ε))) ∧
      (run Q s detTape u).core.pc = 408 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (run Q s detTape u).core.ptrs 0 = 0 ∧ (run Q s detTape u).core.ptrs 1 = 1 ∧
      (run Q s detTape u).core.ptrs 2 = 2 ∧ (run Q s detTape u).core.ptrs 3 = n ∧
      (run Q s detTape u).core.ptrs 4 = d ∧ (run Q s detTape u).core.ptrs 5 = ((2 ^ Nat.clog 2 d : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 6 = Nat.clog 2 d ∧ (run Q s detTape u).core.ptrs 7 = walkLen ε ∧
      (run Q s detTape u).core.ptrs 8 = ((16 ^ walkLen ε : ℕ) : ℤ) ∧ (run Q s detTape u).core.ptrs 9 = 0 ∧
      (run Q s detTape u).core.ptrs 14 =
        wB + ((2 ^ Nat.clog 2 d * 16 ^ walkLen ε : ℕ) : ℤ) + ((2 ^ Nat.clog 2 d : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 15 = 64 ∧ (run Q s detTape u).core.ptrs 36 = wB ∧
      (run Q s detTape u).core.ptrs 40 = wB + ((2 ^ Nat.clog 2 d * 16 ^ walkLen ε : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 41 = 1 ∧
      (run Q s detTape u).core.regs 0 = ε ∧ (run Q s detTape u).core.regs 2 = ε * ε * (1 / 1000000) ∧
      (run Q s detTape u).core.regs 4 = ε * (1 / 100) ∧
      (∀ i : ℕ, i < n → (run Q s detTape u).integerMemory (64 + i) = 1 + (i : ℤ) * d) ∧
      AllW (run Q s detTape u) (Nat.clog 2 d) (walkLen ε) wB (2 ^ Nat.clog 2 d) ∧
      64 + (n : ℤ) ≤ wB ∧
      (∀ y, y ∉ Finset.Icc 1 49 → (run Q s detTape u).core.ptrs y = s.core.ptrs y) ∧
      (∀ y, y ∉ Finset.range 9 → (run Q s detTape u).core.regs y = s.core.regs y) ∧
      (run Q s detTape u).core.mem = s.core.mem ∧
      (∀ z, ¬ (64 ≤ z ∧ z < wB + ((2 ^ Nat.clog 2 d * 16 ^ walkLen ε : ℕ) : ℤ)) →
        (run Q s detTape u).integerMemory z = s.integerMemory z) := by sorry

end DetANN.Thm11
