-- Prove2me | Theorems.hex_1f.hex_64.Thm_CatalyticLib_poly_program
-- name    : CatalyticLib.poly_program
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T16:40:56.404184+00:00
-- url     : https://prove2.me/theorems/1f64b668-0c6f-54e0-a475-8f9296793b99
-- title:
--   A register program evaluating a polynomial with natural coefficients
-- statement:
--   The register language is the one of the platform's catalytic matching development: a program has $R$ registers holding numbers below $2^W$ for a width $W$, a two-way input head, a head on the catalytic tape and an append-only output; a *state* records the registers, the two head positions, the catalytic tape and the output.
--
--   Let $p$ be a polynomial with natural coefficients, let $R$ be a number of registers and $b$ an offset with $b+8\le R$. There are a program $P$ with $R$ registers and a constant $K$, depending only on $p$, $R$ and $b$, such that from every state whose registers are all below $2^W$ and whose register $b$ holds a value $n$ with $p(n+1)<2^W$, the program halts within $K\,(p(n+1)+n+2)$ steps in a state where register $b+1$ holds $p(n)$, every register outside $b+1,\dots,b+7$ is unchanged, including register $b$, all registers are below $2^W$, and the input head, the catalytic head, the catalytic tape and the output are unchanged.
--
--   This is the arithmetic needed to compute the length of a catalytic tape from the length of an input.
-- source:
--   Standard simulation lemmas used to prove closure under logspace reductions (composition by recomputation); no single source. Stated for the machine model of H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_1c.Def_CatalyticNC2_Uniform
import Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction

namespace CatalyticLib

/-- A register program evaluating the polynomial `p` with natural coefficients: with `n` in
register `base`, it puts `p.eval n` in register `base + 1`, touching only registers in
`[base + 1, base + 8)`, provided `p.eval (n + 1) < 2 ^ W`. -/
theorem poly_program (p : Polynomial ℕ) (R base : ℕ) (hR : base + 8 ≤ R) :
    ∃ (P : CatalyticMatching.Impl.Prog R) (K : ℕ),
      ∀ (x : List Bool) (W : ℕ) (s : CatalyticMatching.Impl.St R),
        (∀ r, s.reg r < 2 ^ W) →
        p.eval (s.reg ⟨base, by omega⟩ + 1) < 2 ^ W →
        CatalyticMatching.Impl.Terminates x W P s (fun s' =>
          s'.reg ⟨base + 1, by omega⟩ = p.eval (s.reg ⟨base, by omega⟩) ∧
          (∀ r : Fin R, (r.val < base + 1 ∨ base + 8 ≤ r.val) → s'.reg r = s.reg r) ∧
          (∀ r, s'.reg r < 2 ^ W) ∧
          s'.ih = s.ih ∧ s'.ch = s.ch ∧ s'.cat = s.cat ∧ s'.out = s.out)
          (K * (p.eval (s.reg ⟨base, by omega⟩ + 1) + s.reg ⟨base, by omega⟩ + 2)) := by sorry

end CatalyticLib
