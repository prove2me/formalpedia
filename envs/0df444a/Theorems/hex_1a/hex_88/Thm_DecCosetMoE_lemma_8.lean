-- Prove2me | Theorems.hex_1a.hex_88.Thm_DecCosetMoE_lemma_8
-- name    : DecCosetMoE.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:07:51.641778+00:00
-- url     : https://prove2.me/theorems/1a8897cd-0082-59e9-aa0f-89643801af14
-- title:
--   Lemma 8 (Trivial success in the point-function experiment)
-- statement:
--   For the experiment of Definition 26 (any well-formed copy-protection scheme, any valid point-function circuits, any QPT-samplable $D$ on $X_\lambda$), with $\mathrm{cp}(D_\lambda)=\sum_x\Pr[D_\lambda=x]^2$: $p^{PF,D}_{triv}(\lambda)=\frac12+\frac12\mathrm{cp}(D_\lambda)\le\frac12+\frac12 2^{-\tilde H_\infty(D_\lambda)}$; consequently, if $\tilde H_\infty(D_\lambda)\ge\lambda^c$ for some $c>0$, then $p^{PF,D}_{triv}(\lambda)-\frac12$ is negligible.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - generalization: one fixed universal gate set (implicit) → every gate set G; reason: the statement holds for each gate set, in particular for the fixed one
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - encoding: a QPT-samplable distribution D over X_λ → the output distribution of a QPT sampler with outputs in {0,1}^{ℓin}; reason: QPT-samplable means exactly this
--   - generalization: the copy-protection scheme of the experiment → every well-formed scheme (states normalized), correct or not; reason: the trivial value depends only on the dummy receiver
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Lemma 8, p. 53

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Lemma 8 (Trivial success in the point-function experiment)** (arXiv:2608.18841v2, Lemma 8,
pp. 53–54). For the experiment of Definition 26 (any well-formed copy-protection scheme, any valid
point-function circuits, any QPT-samplable `D` on `X_λ`), with `cp(D_λ) = Σ_x Pr[D_λ = x]²`:
`p^{PF,D}_triv(λ) = 1/2 + cp(D_λ)/2 ≤ 1/2 + 2^{−H̃∞(D_λ)}/2` (eq. (52)). Consequently, if
`H̃∞(D_λ) ≥ λ^c` for some `c > 0`, then `p^{PF,D}_triv(λ) = 1/2 + negl'(λ)` (eq. (53)). -/
theorem lemma_8 (G : GateSet) (CP : UPOScheme) (hCP : CP.Valid) (lin sz : ℕ → ℕ)
    (pt : Str → BCirc) (hpt : PointBuilder.Valid pt lin sz) (Ds : QAlg G) (hDs : SamplesX Ds lin) :
    (∀ lam, pTrivPF CP pt Ds lam = 1 / 2 + collP (Ds.outDist noO (unary lam)) / 2 ∧
      1 / 2 + collP (Ds.outDist noO (unary lam)) / 2 ≤
        1 / 2 + (2 : ℝ) ^ (-minEnt (Ds.outDist noO (unary lam))) / 2) ∧
    ∀ c : ℝ, 0 < c → (∀ lam : ℕ, (lam : ℝ) ^ c ≤ minEnt (Ds.outDist noO (unary lam))) →
      IsNegl fun lam => pTrivPF CP pt Ds lam - 1 / 2 := by sorry

end DecCosetMoE
