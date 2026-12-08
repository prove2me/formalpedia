-- Prove2me | Theorems.hex_36.hex_67.Thm_YardMAC_Degradable_section_9_3_capacity
-- name    : YardMAC.Degradable.section_9_3_capacity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:27:47.913215+00:00
-- url     : https://prove2.me/theorems/366731f9-aaa0-543e-83ad-8e5240783e5d
-- title:
--   Section 9.3 — $Q(\mathcal N)=\max_\rho I_c(\rho,\mathcal N)=\max_\rho\{H(\mathcal N\Delta(\rho))-H(\mathcal N^c\Delta(\rho))\}=\max_p\{H(X)-H(\sum_xp(x)\varphi_x)\}$, generalized dephasing
-- statement:
--   Let $\mathcal N:A'\to B$ be a generalized dephasing channel of $d$-level systems ($d\ge1$, labels in a finite set $X$), with dephasing basis $\{|x\rangle_{A'}\}$, corresponding basis $\{|x\rangle_B\}$, unit vectors $|\varphi_x\rangle\in\mathbb C^E$, isometric extension $U=\sum_x|x\rangle_B|\varphi_x\rangle_E\langle x|_{A'}$, complement $\mathcal N^c=\operatorname{Tr}_BU(\cdot)U^\dagger$, and let $\Delta$ be complete dephasing of $A'$ in the dephasing basis. Let $I_c(\rho,\mathcal N)=H(\mathcal N(\rho))-H(\mathcal N^c_W(\rho))$ be computed from any isometric extension $W:A'\to BF$ of $\mathcal N$, and $I_c(\rho,\mathcal N^{\otimes k})$ from $W^{\otimes k}$. Let $Q(\mathcal N)=\lim_{k\to\infty}\frac1k\max_{\rho}I_c(\rho,\mathcal N^{\otimes k})$, $\rho$ over states of $A'^k$ (the characterization of the quantum capacity on p. 46). Then the maxima $\max_\rho I_c(\rho,\mathcal N^{\otimes k})$ ($k\ge1$) are attained, the limit exists, and
--   $$Q(\mathcal N)=\max_\rho I_c(\rho,\mathcal N)=\max_\rho\{H(\mathcal N(\rho))-H(\mathcal N^c(\rho))\}=\max_\rho\{H(\mathcal N\circ\Delta(\rho))-H(\mathcal N^c\circ\Delta(\rho))\}=\max_{p(x)}\Bigl\{H(X)-H\Bigl(\sum_xp(x)\varphi_x\Bigr)\Bigr\}$$
--   with all four maxima attained, where $\rho$ ranges over states of $A'$, $p$ over probability vectors on $X$, $\varphi_x=|\varphi_x\rangle\langle\varphi_x|$ and $H(X)=-\sum_xp(x)\log_2p(x)$.
--
--   The first link $Q(\mathcal N)=\max_\rho I_c(\rho,\mathcal N)$ is stated with $Q(\mathcal N)$ the regularized coherent information of p. 46. Related Open items on Prove2Me state the operational form for generalized dephasing channels (`QAlgorithms.Papers.Independent.Renew46.P36.dephasingDegradable`) and the regularized form for every degradable channel in another framework (`WildeQIT.Degradable.corollary_13_5_1`).
--
--   Differences from the source:
--   - reading: channels N : A′ → B with |A| = |B| = d → |A′| = |B| = d: A′ and B are indexed by one label set X; reason: A is not a system of the channel; the next sentence pairs the basis {|x⟩_A′} with a corresponding basis {|x⟩_B}
--   - reading: Q(N), the quantum capacity (operational definition in §4.3) → the regularized coherent information lim_k (1/k) max_ρ Ic(ρ, N^{⊗k}), stated as ∃ q, (∀ k ≥ 1, IsGreatest {Ic(ρ, N^{⊗k})} (q k)) ∧ q k / k → M with Ic(ρ, N^{⊗k}) = chanCoherentInfo (tensorPowIso W k) ρ; reason: p. 46 gives this formula as the characterization of Q(N) used throughout; the operational coding definition is outside this chapter
--   - encoding: a generalized dephasing channel N (a basis with N(|x⟩⟨x|) = |x⟩⟨x|) → the channel isoChannel (dephasingIso Va Vb φ) of U = Σ_x |x⟩_B|φ_x⟩_E⟨x|_A′, bases the columns of unitaries Va, Vb, unit vectors φ x ∈ ℂ^E; reason: the source states that every such channel has this isometric extension (p. 127), and every such U gives one
--   - encoding: max_ρ, max_p(x) → ∃ M, IsGreatest S M for each of the four value sets S; reason: IsGreatest says the maximum is attained and equals M, which is what "max" asserts; the four maxima are equal
--   - encoding: Ic(ρ, N) for a fixed isometric extension → chanCoherentInfo W ρ for an arbitrary isometric extension W : Matrix (X × F) X ℂ of N; reason: the source defines Ic(ρ, N) via any extension and notes the value does not depend on it (p. 46)
--   - encoding: d-level systems → [Nonempty X]; reason: excludes only d = 0, where no state exists and no maximum is defined
-- source:
--   arXiv:quant-ph/0506050v1, Section 9.3 (quantum capacity of a generalized dephasing channel), p. 129

import Mathlib
import Definitions.hex_db.hex_26.Def_YardMAC_Degradable_Dephasing

noncomputable section

namespace YardMAC.Degradable

open QAlgorithms
open scoped Matrix

/-- §9.3 (quantum capacity of a generalized dephasing channel), the whole chain, p. 129
(PDF 138), with `Q(N)` the regularized coherent information of p. 46 (PDF 55),
`Q(N) = lim_{k→∞} (1/k) max_{ρ on A′^k} I_c(ρ, N^{⊗k})`. Let `N : A′ → B`
(`|A′| = |B| = d = |X| ≥ 1`) be a generalized dephasing channel with
isometric extension `U = ∑ₓ |x⟩_B|φₓ⟩_E⟨x|_{A′}` (dephasing basis `|x⟩_{A′} = Va eₓ`,
corresponding basis `|x⟩_B = Vb eₓ`, unit vectors `φₓ`), complement `N^c = Tr_B U(·)U†`, and `∆`
the complete dephasing of `A′` in its dephasing basis. Then, for every isometric extension
`W : A′ → BF` of `N` (used to compute `I_c(ρ, N)`, and `W^{⊗k}` for `I_c(ρ, N^{⊗k})`),
`Q(N) = max_ρ I_c(ρ, N) = max_ρ {H(N(ρ)) − H(N^c(ρ))} = max_ρ {H(N∘∆(ρ)) − H(N^c∘∆(ρ))}
 = max_{p(x)} {H(X) − H(∑ₓ p(x) φₓ)}`:
the maxima `q k = max_ρ I_c(ρ, N^{⊗k})` (`k ≥ 1`) and the four maxima of the chain exist,
`q k / k → M`, and the four maxima equal `M` (`ρ` over density matrices on `A′`, `p` over
probability vectors on `X`,
`φₓ = |φₓ⟩⟨φₓ|`, `H(X) = H(p)` the Shannon entropy; all in bits). -/
theorem section_9_3_capacity {X E F : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    (Va Vb : Matrix X X ℂ) (hVa : Va ∈ Matrix.unitaryGroup X ℂ)
    (hVb : Vb ∈ Matrix.unitaryGroup X ℂ) (φ : X → E → ℂ) (hφ : ∀ x, IsUnitVector (φ x))
    (W : Matrix (X × F) X ℂ) (hW : IsIsometry W)
    (hWN : ∀ τ : Matrix X X ℂ, isoChannel W τ = isoChannel (dephasingIso Va Vb φ) τ) :
    ∃ M : ℝ,
      (∃ q : ℕ → ℝ,
        (∀ k : ℕ, 1 ≤ k → IsGreatest {r | ∃ ρ : Matrix (Fin k → X) (Fin k → X) ℂ,
          IsDensityMatrix ρ ∧ r = chanCoherentInfo (tensorPowIso W k) ρ} (q k)) ∧
        Filter.Tendsto (fun k : ℕ => q k / k) Filter.atTop (nhds M)) ∧
      IsGreatest {r | ∃ ρ : Matrix X X ℂ, IsDensityMatrix ρ ∧ r = chanCoherentInfo W ρ} M ∧
      IsGreatest {r | ∃ ρ : Matrix X X ℂ, IsDensityMatrix ρ ∧
        r = vnEntropy (isoChannel (dephasingIso Va Vb φ) ρ) -
          vnEntropy (isoComplement (dephasingIso Va Vb φ) ρ)} M ∧
      IsGreatest {r | ∃ ρ : Matrix X X ℂ, IsDensityMatrix ρ ∧
        r = vnEntropy (isoChannel (dephasingIso Va Vb φ) (dephase Va ρ)) -
          vnEntropy (isoComplement (dephasingIso Va Vb φ) (dephase Va ρ))} M ∧
      IsGreatest {r | ∃ p : X → ℝ, IsProbVector p ∧
        r = shannonBits p - vnEntropy (∑ x, (p x : ℂ) • pureState (φ x))} M := by sorry

end YardMAC.Degradable
