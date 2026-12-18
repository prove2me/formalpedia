-- Prove2me | Theorems.hex_33.hex_4f.Thm_RealQT_lemma_A_20
-- name    : RealQT.lemma_A_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:41.637659+00:00
-- url     : https://prove2.me/theorems/334f7ba8-c012-5c1b-a30f-018a2cef50e3
-- title:
--   Lemma A.20 — relocalised effects: the multilocal image is an RQT model with operationally independent sources (corrected: sign-repaired $\tau$)
-- statement:
--   Let $n\ge1$ subsystems have complex spaces $\mathbb C^{d_i}$, partitioned into sources and into measurement groups (party-wise layout). With effects mapped by the relocalised map $\tau\circ\bar\Gamma$ (Definition A.18, sign-repaired), the image of the multilocal QT model is a sub-model of a multilocal RQT model whose only modification is that independent sources are represented by operationally independent states:
--
--   1. for QT states $\rho_s$ of the sources, $\tfrac12\bar\Gamma^{(n)}\{\rho_1\otimes_K\cdots\otimes_K\rho_p\}$ is an RQT state, operationally independent with respect to the sources;
--   2. for a QT POVM $\{F_x\}_x$ on a measurement group and any site $j$ of the group, $\{(\tau_j\circ\bar\Gamma)\{F_x\}\}_x$ is an RQT POVM;
--   3. for every QT state $\rho$, Hermitian $F_t$ on the measurement groups and sites $j_t$ in them,
--   $$\operatorname{Re}\operatorname{tr}[\rho(F_1\otimes_K\cdots\otimes_KF_m)]=\operatorname{tr}\big[\tfrac12\bar\Gamma^{(n)}\{\rho\}\,\big((\tau_{j_1}\circ\bar\Gamma)\{F_1\}\otimes_K\cdots\otimes_K(\tau_{j_m}\circ\bar\Gamma)\{F_m\}\big)\big].$$
--
--   Differences from the source:
--   - reading: 'through the pair of maps $(\tfrac12\bar\Gamma^{(n)},\bar\Gamma^{(n)})$ … whose only modification is operational independence' → states by $\tfrac12\bar\Gamma^{(n)}$, effects by the relocalised $\tau\circ\bar\Gamma$, and (1)–(3); reason: the proof (p. 41) relocalises the effects with Lemma A.19; with $\bar\Gamma^{(k)}$ effects the POVMs sum to $\bar I^{(k)}\otimes\mathbb 1$ (Lemma A.17)
--   - correction: Definition A.18 as printed → sign-repaired $\tau$; reason: see Lemma A.19
--   - generalization: (3) for effects and one choice of sites → (3) for all Hermitian $F_t$ and every choice of sites $j_t$; reason: effects are Hermitian; the source fixes one site per group
--   - encoding: partitions of the parties into sources / measurement groups → labellings $b:\{1..n\}\to\{1..p\}$ onto (nonempty blocks), operators on blocks indexed by the subsystems of the block; reason: the factor order (the source's $\cong$ and permutations $\Pi$) is explicit in the indexing
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 41 (PDF p. 41), Lemma A.20

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_2d.hex_85.Def_RealQT_reloc
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Lemma A.20** (p. 41). With the effects relocalised by `τ ∘ Γ̄` (sign-repaired Definition A.18),
the image of the `n`-partite multilocal QT model under `(½Γ̄⁽ⁿ⁾, τ ∘ Γ̄)` is a sub-model of an
`n`-partite multilocal RQT model whose only modification is that independent sources are
represented by operationally independent states. For `n ≥ 1` subsystems, a source partition `S` and a
measurement partition `M` (party-wise layout):
(a) for QT states `ρ_s` of the source blocks, `½Γ̄⁽ⁿ⁾{⊗_{K,s} ρ_s}` is an RQT state, operationally
independent w.r.t. `S`;
(b) for a QT POVM `{F_x}` on a measurement block and any site `j` of the block,
`{(τ_j ∘ Γ̄){F_x}}_x` is an RQT POVM;
(c) for every QT state `ρ`, Hermitian `F_t` on the measurement blocks and sites `j_t` in the blocks,
`Re tr[ρ (⊗_{K,t} F_t)] = tr[½Γ̄⁽ⁿ⁾{ρ} (⊗_{K,t} (τ_{j_t} ∘ Γ̄){F_t})]`. -/
theorem lemma_A_20 (n : ℕ) (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (p m : ℕ) (bS : Fin n → Fin p) (hbS : Function.Surjective bS)
    (bM : Fin n → Fin m) (hbM : Function.Surjective bM) :
    (∀ ρs : ∀ s, Matrix (BlockSpace κ bS s) (BlockSpace κ bS s) ℂ, (∀ s, IsDensity (ρs s)) →
      IsDensity ((1 / 2 : ℝ) • nGammaPW (blockKron bS ρs)) ∧
      IsOpIndep bS ((1 / 2 : ℝ) • nGammaPW (blockKron bS ρs))) ∧
    (∀ (t : Fin m) (j : {i : Fin n // bM i = t}) (α : Type) [Fintype α]
        (F : α → Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ),
      IsPOVM F → IsPOVM (fun x => relocPW j (F x))) ∧
    (∀ (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (F : ∀ t, Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ)
        (j : ∀ t, {i : Fin n // bM i = t}),
      IsDensity ρ → (∀ t, (F t).IsHermitian) →
      (ρ * blockKron bM F).trace.re =
        ((1 / 2 : ℝ) • nGammaPW ρ * blockKron bM (fun t => relocPW (j t) (F t))).trace) := by sorry

end RealQT
