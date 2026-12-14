-- Prove2me | Theorems.hex_2b.hex_08.Thm_CloningCopy_lemma_S4
-- name    : CloningCopy.lemma_S4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:38.983605+00:00
-- url     : https://prove2.me/theorems/2b089904-1a6a-5917-b721-71897ef02b58
-- title:
--   Lemma S4 — size matching: $c^\mu_{\lambda,\nu}>0\Rightarrow|\mu|=|\lambda|+|\nu|$
-- statement:
--   For every $d$ and all length-$d$ staircases $\lambda,\nu,\mu$: if $c^\mu_{\lambda,\nu}>0$, i.e. there is a nonzero $\mathrm U(d)$-intertwiner $V^d_\mu\to V^d_\lambda\otimes V^d_\nu$, then
--
--   $$|\mu|=|\lambda|+|\nu|.$$
--
--   Differences from the source:
--   - encoding: c^µ_{λ,ν}, the multiplicity in the CG decomposition (S8) → cgMult λ ν µ = dim Hom_{U(d)}(V^d_µ, V^d_λ ⊗ V^d_ν); reason: equal by Schur's lemma (Lemma S1); the proof of Lemma S4 itself uses a nonzero intertwiner
--   - encoding: Weyl module V^d_κ of a length-d staircase κ (defined in Refs. [4, 6]), with GT-adapted projectors → CloningCopy.WeylModule κ: the published Schur module of the partition κ + m(κ)·1 (m(κ) = max_i max(0, −κ_i)) in its orthonormal basis, with U(d) acting by det^{−m(κ)} · A^{⊗cells}; P^{d,l}, Q_{κ,q} as orthogonal projectors onto the U(d−l)-fixed and weight-q subspaces; E^{i,j}_κ = d/dt φ_κ(I + t|i⟩⟨j|) at t = 0; 0-based indices; reason: a unitary representation isomorphic to the paper's V^d_κ (same highest weight, z·I acts by z^{|κ|} as in (S4)); the projectors are the paper's in the GT convention (S91), (S111); every statement quantifies over all isometric intertwiners, so it is invariant under unitary change of model
-- source:
--   Jeon, Sohn, Oh, Optimal copy complexity of quantum state cloning, arXiv:2608.24484v1, Supplemental Material, Lemma S4, p. 3

import Mathlib
import Definitions.hex_52.hex_09.Def_CloningCopy_Weyl

noncomputable section

open MixedCloning.Optimal
open scoped TensorProduct

namespace CloningCopy

attribute [local instance] Classical.propDecidable

/-- Lemma S4 (Supplemental Material, p. 3; PDF 9). Size matching: for length-`d` staircases
`λ, ν, μ`, if `c^μ_{λ,ν} > 0` then `|μ| = |λ| + |ν|`. -/
theorem lemma_S4 (d : ℕ) (la nu mu : Staircase d) (h : 0 < cgMult la nu mu) :
    size mu = size la + size nu := by sorry

end CloningCopy
