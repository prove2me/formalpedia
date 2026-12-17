-- Prove2me | Theorems.hex_24.hex_31.Thm_RamanujanPetersson_EtArithC1b_curveBridge_frobenius_compatible_affineLine
-- name    : RamanujanPetersson.EtArithC1b.curveBridge_frobenius_compatible_affineLine
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-17T17:37:07.245085+00:00
-- url     : https://prove2.me/theorems/24317c26-115a-515f-beb2-343941127323
-- title:
--   Frobenius compatibility of the H^1_c curve bridge on the affine line over a finite field: the boundary sigma-transport at infinity (Weil II 1.1.10)
-- statement:
--   Let $\mathbb F_q$ be a finite field of characteristic $p$, $k$ an algebraically closed field algebraic over $\mathbb F_q$, $F_K = \mathrm{Frac}\, k[X]$, and let $\varphi$ be a Frobenius lift in $\pi_1(\mathbb A^1_{\mathbb F_q})$ (the Galois group of the maximal extension of $\mathbb F_q(T)$ unramified over $\mathbb F_q[T]$, $\varphi$ acting as $x \mapsto x^q$ on the constants). Let $\tau$, $\tau_A$, $\tau_K$ be ring automorphisms of $k$, $k[X]$, $F_K$ such that $\tau_K$ extends $\tau_A$, the twisted action $\tilde\sigma_\varphi$ of $\varphi$ on the maximal extension of $F_K$ unramified over $k[X]$ restricts to $\tau_K$ on $F_K$, and the chart $\mathbb A^1_k \hookrightarrow \mathbb P^1_k$ intertwines $\mathrm{Spec}\,\tau_A$ with the automorphism of $\mathbb P^1_k$ induced by $\tau$. Let $\Lambda$ be a finite commutative ring and $(\mathcal G, \Phi)$ a Weil sheaf of $\Lambda$-modules on $\mathbb A^1_k$ (Weil structure along $\mathrm{Spec}\,\tau_A$) with $\mathcal G$ lisse.
--
--   Then there is a boundary datum at infinity, namely a permutation $\tau_B$ of the boundary points of $\mathbb A^1_k \subset \mathbb P^1_k$ and elements $h_B(t) \in \pi_1(\mathbb A^1_k)$ that conjugate the $\tilde\sigma_\varphi$-transported inertia group at $t$ into the inertia group at $\tau_B(t)$, which is a Frobenius datum at the boundary of $\mathbb A^1_{\mathbb F_q}$ for $\varphi$, and such that the curve bridge $e : H^1_c(\mathbb A^1_k, \mathcal G) \to H^1_c(\pi_1, \mathcal G_{\bar\eta})$ (compactly supported $H^1$ of the fibre representation relative to the boundary inertia groups) carries the arithmetic Frobenius of $(\mathcal G, \Phi)$ on $H^1_c$ to the $\pi_1$-model Frobenius defined by $(\varphi, \tau_B, h_B)$: $e(F^* y) = \mathrm{Frob}_{\tau_B, h_B}(e(y))$ for every $y \in H^1_c(\mathbb A^1_k, \mathcal G)$.
--
--   This is the boundary $\sigma$-transport on $\mathbb A^1$ (Deligne, Weil II 1.1.10; SGA 4 1/2, Rapport 1.6) in the $\pi_1$ model: the twisted specialization at infinity holds, so the curve bridge is Frobenius-compatible on all of $H^1_c(\mathbb A^1, \mathcal G)$ with no hypothesis on the boundary.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EC1b_041`, whose import closure is a library on étale sheaves, their compactly supported cohomology and the étale fundamental group built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms).
--
--   `Pi1 A K` is the Galois group of the maximal extension `maxUnram A K` of `K = Frac A` unramified over `A`; `sigTA1 p Fq k FK φ` is the twisted action of `φ` on `maxUnram k[X] FK`, `adPi` the induced conjugation of `Pi1 k[X] FK`. `chartA1 k : Spec k[X] ⟶ P1 k` is the standard chart, `sigP1 τ` and `specAut τA` the automorphisms of `P¹_k` and `A¹_k` induced by `τ` and `τA`. `WeilSh Λ X` is a sheaf `W.G` of `Λ`-modules on the small étale site with a Weil structure, here on `A¹_k` along `specAut τA` (`P1.cptOfSig` packages the compactification `A¹ ⊂ P¹` with its σ-structure); `IsLisse Λ W.G`: locally constant with finite stalks. `Bd (chartA1 k)` are the boundary points of `A¹` in `P¹` and `Inert.inertP1 FK (chartA1 k) t` the inertia group at `t` inside `Pi1 k[X] FK`. `Lefschetz.FrobSpec (CP4a.bdryInf Fq (RatFunc Fq)) ψ τ h` says that `(ψ, τ, h)` is a Frobenius datum at the boundary point `∞` of `A¹_{F_q}` (`ψ⁻¹ • P s = h_s • P (τ s)`), with `EtArithC1.tauA1` and `hA1` the boundary permutation and elements induced by `τB`, `hB`. `(CurveHn.P1.cptOf (chartA1 k)).Hc Λ Set.univ W.G 1` is `H¹_c(A¹_k, G)`, `arA1` the arithmetic Frobenius on it, `eA1f` the curve bridge to `curveH1c` (group cohomology of the fibre representation relative to the boundary inertia groups) and `frobA1` the `π₁`-model Frobenius `frobH1c` on `curveH1c` built from `(φ, τB, hB, hBc)`.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6; A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_89.hex_06.Def_RPLib_FX_EC1b_041
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Degeneration

theorem RamanujanPetersson.EtArithC1b.curveBridge_frobenius_compatible_affineLine
    (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
    [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
    [IsFractionRing k[X] FK]
    (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ)
    (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
    (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
      algebraMap FK (maxUnram k[X] FK) (τK c))
    (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
    (Λ : Type) [CommRing Λ] [Finite Λ]
    (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k)
    (W : WeilSh Λ (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eX) (hG : IsLisse Λ W.G) :
    ∃ (τB : Bd (chartA1 k) → Bd (chartA1 k)) (hB : Bd (chartA1 k) → Pi1 k[X] FK)
      (hBc : ∀ (t : Bd (chartA1 k)) (y : Pi1 k[X] FK), y ∈ Inert.inertP1 FK (chartA1 k) t.1 →
        (hB t)⁻¹ * (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm y * hB t ∈
          Inert.inertP1 FK (chartA1 k) (τB t).1),
      Lefschetz.FrobSpec (CP4a.bdryInf Fq (RatFunc Fq)) (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)
          (EtArithC1.tauA1 p Fq k FK τB) (hA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ) τB hB) ∧
        ∀ y : (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).Hc Λ Set.univ W.G 1,
          eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG (arA1 k τ τA Λ hU W y) =
            frobA1 p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG τB hB hBc
              (eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG y) := by
  sorry
