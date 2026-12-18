-- Prove2me | Theorems.hex_02.hex_ed.Thm_RealQT_lemma_A_17
-- name    : RealQT.lemma_A_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:26.499519+00:00
-- url     : https://prove2.me/theorems/02ed7620-5934-53e7-be33-552618bc3c21
-- title:
--   Lemma A.17 — multilocal image: operationally independent states, effects summing to $\bar I^{(k)}$
-- statement:
--   Let $n\ge1$ subsystems have complex spaces $\mathbb C^{d_i}$, partitioned into sources $S_1,\dots,S_p$ and measurement groups $M_1,\dots,M_m$ (party-wise layout on the real side). The image of the multilocal QT model under $(\tfrac12\bar\Gamma^{(n)},\bar\Gamma^{(n)})$ is a sub-model of a multilocal RQT model with two modifications:
--
--   1. for QT states $\rho_s$ of the sources, $\tfrac12\bar\Gamma^{(n)}\{\rho_1\otimes_K\cdots\otimes_K\rho_p\}$ is an RQT state, operationally independent with respect to the sources (real POVMs);
--   2. for a QT POVM $\{F_x\}_x$ on a measurement group of $k$ subsystems, each $\bar\Gamma^{(k)}\{F_x\}$ is real symmetric positive semidefinite and $\sum_x\bar\Gamma^{(k)}\{F_x\}=\bar I^{(k)}\otimes\mathbb 1$ (not $\mathbb 1$);
--   3. for every QT state $\rho$ and Hermitian $F_t$ on the measurement groups,
--   $$\operatorname{Re}\operatorname{tr}[\rho(F_1\otimes_K\cdots\otimes_KF_m)]=\operatorname{tr}\big[\tfrac12\bar\Gamma^{(n)}\{\rho\}\,(\bar\Gamma\{F_1\}\otimes_K\cdots\otimes_K\bar\Gamma\{F_m\})\big].$$
--
--   Differences from the source:
--   - reading: 'form a sub-model … with the modifications' → the conjunction of (1)–(3); reason: the source's notion of sub-model made explicit
--   - generalization: (3) for effects → (3) for all Hermitian $F_t$; reason: effects are Hermitian
--   - encoding: partitions of the parties into sources / measurement groups → labellings $b:\{1..n\}\to\{1..p\}$ onto (nonempty blocks), operators on blocks indexed by the subsystems of the block; reason: the factor order (the source's $\cong$ and permutations $\Pi$) is explicit in the indexing
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 37 (PDF p. 37), Lemma A.17

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Lemma A.17** (p. 37). The image of the `n`-partite multilocal QT model under `(½Γ̄⁽ⁿ⁾, Γ̄⁽ⁿ⁾)` is a
sub-model of an `n`-partite multilocal RQT model in which (i) independent sources are represented by
operationally independent states and (ii) the `k`-partite joint effects of a measurement block sum to
`Ī⁽ᵏ⁾ ⊗ 1` instead of `1`. For `n ≥ 1` subsystems, a source partition `S` and a measurement partition
`M` (party-wise layout):
(a) for QT states `ρ_s` of the source blocks, `½Γ̄⁽ⁿ⁾{⊗_{K,s} ρ_s}` is an RQT state, operationally
independent w.r.t. `S` (real POVMs);
(b) for a QT POVM `{F_x}` on a measurement block of `k` subsystems, each `Γ̄⁽ᵏ⁾{F_x}` is real symmetric
positive semidefinite and `∑_x Γ̄⁽ᵏ⁾{F_x} = Ī⁽ᵏ⁾ ⊗ 1`;
(c) `Re tr[ρ (⊗_{K,t} F_t)] = tr[½Γ̄⁽ⁿ⁾{ρ} (⊗_{K,t} Γ̄{F_t})]` for every QT state `ρ` and Hermitian
`F_t` on the measurement blocks. -/
theorem lemma_A_17 (n : ℕ) (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (p m : ℕ) (bS : Fin n → Fin p) (hbS : Function.Surjective bS)
    (bM : Fin n → Fin m) (hbM : Function.Surjective bM) :
    (∀ ρs : ∀ s, Matrix (BlockSpace κ bS s) (BlockSpace κ bS s) ℂ, (∀ s, IsDensity (ρs s)) →
      IsDensity ((1 / 2 : ℝ) • nGammaPW (blockKron bS ρs)) ∧
      IsOpIndep bS ((1 / 2 : ℝ) • nGammaPW (blockKron bS ρs))) ∧
    (∀ (t : Fin m) (α : Type) [Fintype α] (F : α → Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ),
      IsPOVM F → (∀ x, (nGammaPW (F x)).PosSemidef) ∧
        ∑ x, nGammaPW (F x) = IbarPW {i : Fin n // bM i = t} (fun i => κ i.1)) ∧
    (∀ (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (F : ∀ t, Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ),
      IsDensity ρ → (∀ t, (F t).IsHermitian) →
      (ρ * blockKron bM F).trace.re =
        ((1 / 2 : ℝ) • nGammaPW ρ * blockKron bM (fun t => nGammaPW (F t))).trace) := by sorry

end RealQT
