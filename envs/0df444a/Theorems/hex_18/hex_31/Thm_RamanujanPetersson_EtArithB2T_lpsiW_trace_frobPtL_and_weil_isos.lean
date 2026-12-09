-- Prove2me | Theorems.hex_18.hex_31.Thm_RamanujanPetersson_EtArithB2T_lpsiW_trace_frobPtL_and_weil_isos
-- name    : RamanujanPetersson.EtArithB2T.lpsiW_trace_frobPtL_and_weil_isos
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:49:25.24073+00:00
-- url     : https://prove2.me/theorems/183102e6-97a2-5766-9ecb-2223ecd21e43
-- title:
--   Artin–Schreier sheaves $\mathcal L_\psi(f)$ as Weil sheaves: the Frobenius at a point over $\mathbb F_{q^r}$ acts by $\psi(\operatorname{Tr} f(s))$, and the canonical isomorphisms are Weil maps
-- statement:
--   Let $\mathbb F_q$ be a finite field with $q$ elements, $\Lambda$ a commutative ring and $\psi\colon (\mathbb F_q, +) \to (\Lambda, \cdot)$ an additive character. All sheaves are étale sheaves of $\Lambda$-modules; $\Lambda_Y$ is the constant sheaf on $Y$.
--
--   *The sheaves $\mathcal L_\psi(f)$.* Let $B_0 \subseteq \mathbb F_q[y]$ be the subalgebra of polynomials invariant under all translations $y \mapsto y + c$ ($c \in \mathbb F_q$), so $B_0 = \mathbb F_q[y^q - y]$, and let $\pi\colon \operatorname{Spec} \mathbb F_q[y] \to \mathbb A^1 = \operatorname{Spec} B_0$ be the Artin–Schreier covering, finite étale Galois with group $\mathbb F_q$ acting by the translations $t_c$. The universal Artin–Schreier sheaf $\mathcal L_\psi$ on $\mathbb A^1$ has as sections over an étale $U \to \mathbb A^1$ the sections $z$ of the constant sheaf $\Lambda$ over $U \times_{\mathbb A^1} \operatorname{Spec} \mathbb F_q[y]$ with $(1 \times t_c)^* z = \psi(c)\, z$ for all $c \in \mathbb F_q$. For a scheme $Y$, a ring map $\iota\colon \mathbb F_q \to \Gamma(Y, \mathcal O_Y)$ and $f \in \Gamma(Y, \mathcal O_Y)$, let $\operatorname{cls}(f)\colon Y \to \mathbb A^1$ be the morphism given on global sections by $\iota$ on constants and $y^q - y \mapsto f$, and put $\mathcal L_\psi(f) = \operatorname{cls}(f)^* \mathcal L_\psi$. It comes with canonical isomorphisms: $p^* \mathcal L_\psi(f) \cong \mathcal L_\psi(p^* f)$ for $p\colon Y' \to Y$ (from $\operatorname{cls}(f) \circ p = \operatorname{cls}(p^* f)$); $\mathcal L_\psi(f + g) \cong \mathcal L_\psi(f) \otimes \mathcal L_\psi(g)$ (the pull-back along $(f, g)\colon Y \to \mathbb A^2$ of the universal addition isomorphism); $\mathcal L_\psi(0) \cong \Lambda_Y$ ($\operatorname{cls}(0)$ factors through the covering, on which $\mathcal L_\psi$ is constant); and $\mathcal L_\psi(-f) \cong \mathcal L_\psi(f)^\vee = \underline{\operatorname{Hom}}(\mathcal L_\psi(f), \Lambda_Y)$, the curry of the pairing $\mathcal L_\psi(-f) \otimes \mathcal L_\psi(f) \cong \mathcal L_\psi(0) \cong \Lambda_Y$.
--
--   *Weil sheaves.* Let $\sigma$ be an automorphism of $Y$. A Weil sheaf on $(Y, \sigma)$ is a sheaf $G$ with an isomorphism $\varphi\colon \sigma^* G \cong G$; a Weil map $(G, \varphi) \to (G', \varphi')$ is a sheaf map $a$ with $\varphi' \circ \sigma^* a = a \circ \varphi$. The tensor product gets $\sigma^*(G \otimes G') \cong \sigma^* G \otimes \sigma^* G' \xrightarrow{\varphi \otimes \varphi'} G \otimes G'$; $\Lambda_Y$ gets the canonical $\sigma^* \Lambda_Y \cong \Lambda_Y$; for $p\colon Y' \to Y$ and an automorphism $\sigma'$ of $Y'$ with $\sigma \circ p = p \circ \sigma'$, the pull-back $p^* G$ gets $\sigma'^* p^* G \cong p^* \sigma^* G \xrightarrow{p^* \varphi} p^* G$. If $\operatorname{cls}(f) \circ \sigma = \operatorname{cls}(f)$ (for instance when $\sigma^*$ fixes $\iota$ and $f$), $\mathcal L_\psi(f)$ is a Weil sheaf $\mathcal L_\psi(f)^W$ with $\varphi\colon \sigma^* \operatorname{cls}(f)^* \mathcal L_\psi \cong (\operatorname{cls}(f) \circ \sigma)^* \mathcal L_\psi = \operatorname{cls}(f)^* \mathcal L_\psi$. The dual $\mathcal L_\psi(f)^\vee$ is made a Weil sheaf by transporting the structure of $\mathcal L_\psi(-f)^W$ along $\mathcal L_\psi(-f) \cong \mathcal L_\psi(f)^\vee$.
--
--   *Frobenius at points.* Let $K$ be a separably closed field, $\tau$ an automorphism of $K$ with $\tau(x) = x^q$ for all $x \in K$, and $\sigma_K = \operatorname{Spec} \tau$. For a $K$-point $s\colon \operatorname{Spec} K \to Y$ put $s' = \sigma^{-1} \circ s \circ \sigma_K$, so that $\sigma \circ s' = s \circ \sigma_K$. For a Weil sheaf $(G, \varphi)$ this square gives a stalk transport $G_s \to (\sigma^* G)_{s'} \xrightarrow{\varphi} G_{s'}$. The point $s$ lies over $\mathbb F_{q^r}$ if the $r$-th iterate of $s \mapsto s'$ fixes $s$, i.e. $\sigma^r \circ s = s \circ \sigma_K^r$; then the composite of the $r$ transports along $s, s', s'', \dots$ is the arithmetic Frobenius of the stalk $G_s$, and the geometric Frobenius $\mathrm{Frob}_s$ is its inverse, a $\Lambda$-linear automorphism of $G_s$. Write $s^\sharp\colon \Gamma(Y, \mathcal O_Y) \to K$ for the map on global sections.
--
--   **Theorem.** Let $\sigma$ be an automorphism of $Y$ and $\iota\colon \mathbb F_q \to \Gamma(Y, \mathcal O_Y)$.
--
--   1. (Frobenius traces) Let $K$, $\tau$ be as above, $f$ with $\operatorname{cls}(f) \circ \sigma = \operatorname{cls}(f)$, $r \ge 0$, $s$ a $K$-point over $\mathbb F_{q^r}$ and $a \in \mathbb F_q$ with $s^\sharp(\iota(a)) = \sum_{i < r} \tau^i(s^\sharp(f))$ (so $a$ is the trace of $f(s) \in \mathbb F_{q^r}$ to $\mathbb F_q$). Then $\mathrm{Frob}_s$ acts on the stalk $\mathcal L_\psi(f)^W_s$ as multiplication by $\psi(a)$, and, if $\Lambda \neq 0$, its trace is $\psi(a)$.
--   2. (Sums) If $\sigma^*$ fixes $\iota$, $f$ and $g$, the isomorphism $\mathcal L_\psi(f + g) \cong \mathcal L_\psi(f) \otimes \mathcal L_\psi(g)$ is a Weil map $\mathcal L_\psi(f + g)^W \to \mathcal L_\psi(f)^W \otimes \mathcal L_\psi(g)^W$.
--   3. (Zero) If $\sigma^*$ fixes $\iota$, the isomorphism $\mathcal L_\psi(0) \cong \Lambda_Y$ is a Weil map $\mathcal L_\psi(0)^W \to \Lambda_Y$.
--   4. (Duality) If $\sigma^*$ fixes $\iota$ and $f$, the evaluation map $\mathcal L_\psi(f)^\vee \otimes \mathcal L_\psi(f) \to \Lambda_Y$ is a Weil map for the Weil structure on $\mathcal L_\psi(f)^\vee$ described above.
--   5. (Pull-back) For $p\colon Y' \to Y$ and an automorphism $\sigma'$ of $Y'$ with $\sigma \circ p = p \circ \sigma'$, and $f$ with $\operatorname{cls}(f) \circ \sigma = \operatorname{cls}(f)$ and $\operatorname{cls}(p^* f) \circ \sigma' = \operatorname{cls}(p^* f)$ (for $\iota$ and $p^* \circ \iota$), the isomorphism $p^* \mathcal L_\psi(f) \cong \mathcal L_\psi(p^* f)$ is a Weil map $p^* \mathcal L_\psi(f)^W \to \mathcal L_\psi(p^* f)^W$.
--
--   In 2-5, \"is a Weil map\" is stated as: there is a Weil map whose underlying sheaf map is the given one. Role: $\mathcal L_\psi(f)$ is the sheaf whose Frobenius trace function is $x \mapsto \psi(\operatorname{Tr} f(x))$ (used for exponential sums), and 2-5 let one compute with it inside the category of Weil sheaves.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtArithB2T_009`, whose import closure is a library of étale sheaf theory on schemes built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). All types are in `Type` (universe 0). The objects in the statement are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ` (a monoidal category; `⊗` is the sheafified tensor product); `pull f Λ` = the pull-back functor along `f`; `unitSh Λ Y` = the constant sheaf with value `ModuleCat.of Λ Λ`; `homSh F G` = the internal Hom sheaf and `evSh F G : homSh F G ⊗ F ⟶ G` the evaluation map (the sheafification of $(u, x) \mapsto u(x)$); `asBase Fq` = `FixedPoints.subalgebra Fq Fq[X] (Multiplicative Fq)` (the translation-invariant polynomials, $B_0$ above); `Lu Fq Λ ψ` = $\mathcal L_\psi$ on `SX (asBase Fq) = Spec (asBase Fq)`, defined as `FV (asCover Fq) Λ (asRep Fq Λ ψ)` (the subsheaf of sections over the covering on which the deck transformation of $c$ acts by $\psi(c)$); `cls Fq Y ι f` = `Y.toSpecΓ ≫ Spec.map (clsHom Fq ι f)` with `clsHom` sending $y^q - y \mapsto f$; `Lpsi Fq Λ ψ Y ι f` = `(pull (cls Fq Y ι f) Λ).obj (Lu Fq Λ ψ)`; `pullLpsiIso`, `sumIso`, `zeroIso`, `dualIso` are the four canonical isomorphisms above. `WeilSh Λ σ` (fields `G`, `φ : (pull σ.hom Λ).obj G ≅ G`) and `WeilHom Λ W W'` (fields `a`, `comm : (pull σ.hom Λ).map a ≫ W'.φ.hom = W.φ.hom ≫ a`) are Weil sheaves and Weil maps; `tensW`, `unitW Λ σ`, `pullW p hp W` are the tensor product, unit and pull-back Weil sheaves; `LpsiW Fq Λ ψ σ ι f hσ` = `fixW σ (cls Fq Y ι f) hσ (Lu Fq Λ ψ)` is $\mathcal L_\psi(f)^W$ (`fixW σ c hc Q` has `G = (pull c Λ).obj Q` and `φ` = the inverse of the composition isomorphism `pullCompIso` followed by the transport along `hc : σ.hom ≫ c = c`); `dualLW Fq Λ ψ σ ι f hσn` = `transW σ (LpsiW Fq Λ ψ σ ι (-f) hσn) (dualIso Fq Λ ψ Y ι f)` is $\mathcal L_\psi(f)^\vee$ with the transported structure. `sigK τ` = `Spec.map τ` as an automorphism of `Spec K`; `kPt s` is the $K$-point `s` as a geometric point and `(kPt s).stalkF Λ` its stalk functor; `IsPtOver (sigK τ) σ r s` says that `s` is a fixed point of the `r`-th iterate of `s ↦ (sigK τ).hom ≫ s ≫ σ.inv` (equivalently `s ≫ (sigPow σ r).hom = (sigPow (sigK τ) r).hom ≫ s`); `frobPtL τ σ W r s h` is the geometric Frobenius $\mathrm{Frob}_s$ (the inverse of the `Λ`-linear `r`-fold Weil stalk transport `arithPtL`); `topHom s : Γ(Y, ⊤) →+* K` is $s^\sharp$. The fixedness hypotheses are `σ.hom.appTop.hom.comp ι = ι` and `σ.hom.appTop.hom f = f`; the invariance of the classifying map is `σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f`. The hypotheses are satisfiable (e.g. $Y = \operatorname{Spec} \mathbb F_q[t]$, $\sigma = \mathrm{id}$, $f = t$, $K$ an algebraic closure of $\mathbb F_q$ with its $q$-power Frobenius $\tau$, $\Lambda = \mathbb Z[\zeta_p]$, and $s$ any $\mathbb F_{q^r}$-rational point), so the statement is not vacuous.
-- source:
--   P. Deligne, Applications de la formule des traces aux sommes trigonométriques, in Cohomologie étale (SGA 4 1/2), Lecture Notes in Math. 569, §1.4-1.8 (the sheaves L_psi(f), their Frobenius traces and Weil structures); Rapport, §1-2 (Weil sheaves); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116, Chapter 4; lemma B2T of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_8c.hex_1e.Def_RPLib_FX_EtArithB2T_009
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtArithB2T

theorem RamanujanPetersson.EtArithB2T.lpsiW_trace_frobPtL_and_weil_isos
    (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
    {Y : Scheme.{0}} (σ : Y ≅ Y) (ι : Fq →+* Γ(Y, ⊤)) :
    (∀ (K : Type) [Field K] [IsSepClosed K] (τ : K ≃+* K), (∀ x : K, τ x = x ^ Fintype.card Fq) →
      ∀ (f : Γ(Y, ⊤)) (hσ : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) (r : ℕ)
        (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s) (a : Fq),
        topHom s (ι a) = ∑ i ∈ Finset.range r, ((τ : K →+* K) ^ i) (topHom s f) →
        (∀ v : ((kPt s).stalkF Λ).obj (LpsiW Fq Λ ψ σ ι f hσ).G,
          frobPtL τ σ (LpsiW Fq Λ ψ σ ι f hσ) r s h v = ψ a • v) ∧
        (Nontrivial Λ →
          LinearMap.trace Λ (((kPt s).stalkF Λ).obj (LpsiW Fq Λ ψ σ ι f hσ).G)
            (frobPtL τ σ (LpsiW Fq Λ ψ σ ι f hσ) r s h).toLinearMap = ψ a)) ∧
    (σ.hom.appTop.hom.comp ι = ι → ∀ f g : Γ(Y, ⊤), σ.hom.appTop.hom f = f → σ.hom.appTop.hom g = g →
      ∀ (hσs : σ.hom ≫ cls Fq Y ι (f + g) = cls Fq Y ι (f + g))
        (hσf : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) (hσg : σ.hom ≫ cls Fq Y ι g = cls Fq Y ι g),
        ∃ w : WeilHom Λ (LpsiW Fq Λ ψ σ ι (f + g) hσs)
            (tensW σ (LpsiW Fq Λ ψ σ ι f hσf) (LpsiW Fq Λ ψ σ ι g hσg)),
          w.a = (sumIso Fq Λ ψ Y ι f g).hom) ∧
    (σ.hom.appTop.hom.comp ι = ι → ∀ hσ0 : σ.hom ≫ cls Fq Y ι 0 = cls Fq Y ι 0,
        ∃ w : WeilHom Λ (LpsiW Fq Λ ψ σ ι 0 hσ0) (unitW Λ σ), w.a = (zeroIso Fq Λ ψ Y ι).hom) ∧
    (σ.hom.appTop.hom.comp ι = ι → ∀ f : Γ(Y, ⊤), σ.hom.appTop.hom f = f →
      ∀ (hσn : σ.hom ≫ cls Fq Y ι (-f) = cls Fq Y ι (-f)) (hσp : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f),
        ∃ w : WeilHom Λ (tensW σ (dualLW Fq Λ ψ σ ι f hσn) (LpsiW Fq Λ ψ σ ι f hσp)) (unitW Λ σ),
          w.a = evSh (Lpsi Fq Λ ψ Y ι f) (unitSh Λ Y)) ∧
    (∀ {Y' : Scheme.{0}} (σ' : Y' ≅ Y') (p : Y' ⟶ Y) (hp : p ≫ σ.hom = σ'.hom ≫ p) (f : Γ(Y, ⊤))
        (hσ : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f)
        (hσ' : σ'.hom ≫ cls Fq Y' (p.appTop.hom.comp ι) (p.appTop.hom f) =
          cls Fq Y' (p.appTop.hom.comp ι) (p.appTop.hom f)),
        ∃ w : WeilHom Λ (pullW p hp (LpsiW Fq Λ ψ σ ι f hσ))
            (LpsiW Fq Λ ψ σ' (p.appTop.hom.comp ι) (p.appTop.hom f) hσ'),
          w.a = (pullLpsiIso Fq Λ ψ p ι f).hom) := by
  sorry
