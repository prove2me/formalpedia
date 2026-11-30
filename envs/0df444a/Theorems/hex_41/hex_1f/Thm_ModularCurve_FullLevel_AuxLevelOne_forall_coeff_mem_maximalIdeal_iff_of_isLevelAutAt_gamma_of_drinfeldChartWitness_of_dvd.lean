-- Prove2me | Theorems.hex_41.hex_1f.Thm_ModularCurve_FullLevel_AuxLevelOne_forall_coeff_mem_maximalIdeal_iff_of_isLevelAutAt_gamma_of_drinfeldChartWitness_of_dvd
-- name    : ModularCurve.FullLevel.AuxLevelOne.forall_coeff_mem_maximalIdeal_iff_of_isLevelAutAt_gamma_of_drinfeldChartWitness_of_dvd
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:30:14.444979+00:00
-- url     : https://prove2.me/theorems/411feaf0-72b8-595a-b349-790f0ee24a22
-- title:
--   Level automorphisms in Γ(q)∩Γ₀(M') preserve coefficientwise mathfrak m_A-integrality
-- statement:
--   **Data.** A prime $q$ and a nonzero natural number $M'$ with $q \nmid M'$ (`hqM'`); a prime $\ell$ with $\ell \equiv 11 \pmod{12}$ (`hℓ12`) and $\ell \mid M'$ (`hℓM'`); a field $L$ of characteristic zero and an element $\zeta \in L$ which is a primitive $q$-th root of unity (`hζ`), for which there is a ring homomorphism $\iota : L \to \mathbb C$ with $\iota(\zeta) = \exp(2\pi i/q)$ (`hι`). The subgroup $H_1 \le (\mathbb Z/q^2M')^\times$ is (`hH₁`) the intersection of [`ModularCurve.FullLevel.levelH q M'`](def/ModularCurve_FullLevelJacobian.html#L22), itself the kernel of the reduction `ZMod.unitsMap (dvd_sq_mul q M')` of unit groups from modulus $q^2M'$, with the kernel of the reduction of units from modulus $q^2M'$ to modulus $\ell$. The field $K$ is (`hK`) the intermediate field [`ModularCurve.laurentBaseChange L (ModularCurve.xHFunctionField (q ^ 2 * M') H₁)`](def/ModularCurve_LaurentCoeff.html#L103) of the Laurent series field $L((\mathsf q))$ over $L$, i.e. the subfield generated over $L$ by the image, under the coefficientwise map [`ModularCurve.coeffEmb L`](def/ModularCurve_LaurentCoeff.html#L81) induced by $\mathbb Q \to L$, of the function field [`ModularCurve.xHFunctionField (q ^ 2 * M') H₁`](def/ModularCurve_XH.html#L79) inside the Laurent series field over $\mathbb Q$.
--
--   Further, $A$ is a commutative domain which is a discrete valuation ring, henselian local, with algebraically closed residue field, equipped with an $L$-algebra structure making $L$ its fraction field, with $q \in \mathfrak m_A$ (`hAq`) and with $\zeta$ in the image of $A \to L$ (`hζA`); $K$ is an $A$-algebra compatibly with $A \to L \to K$. The element $j \in K$ has Laurent expansion [`ModularCurve.coeffEmb L ModularCurve.jq`](def/ModularCurve_LaurentCoeff.html#L81) (`hj`), the coefficientwise image of the $\mathsf q$-expansion $\mathsf q^{-1}\cdot j_{\mathrm{num}}$ of the modular invariant, and $j \neq 0$ is assumed as an instance. An element $\varpi \in A$ generates $\mathfrak m_A$ (`hϖ`), and an element $\varpi_t \in A$ satisfies $\varpi_t^{\,q^2-1} = q\,u$ for some unit $u$ (`hϖt`).
--
--   **The supersingular point.** An ideal $y$ of the chart algebra $\mathtt{chartAlgFin}\,A\,K\,j = \mathtt{chartAlg}\,A\,K\,\{j\}$ is maximal (`hy`) and contains the image of $\varpi$ (`hϖy`), and is supersingular in the sense (`hss`) that for every algebraically closed field $\Omega$ of characteristic $q$ (with a decidable equality instance) and every ring homomorphism $\varphi$ from the chart algebra to $\Omega$ with kernel $y$, the value $\varphi(\mathtt{jChartFin}\,A\,K\,j)$ lies in [`ModularCurve.ssJSet q Ω`](def/ModularCurve_SupersingularModuli.html#L7), that is: every elliptic Weierstrass curve over $\Omega$ with this $j$-invariant has no nonzero affine point killed by $q$.
--
--   **The rigidity hypothesis `hArig`.** This hypothesis asserts, for every point $z$ of the two-chart integral model $X = \mathtt{TwoChartIntegralModel}\,A\,K\,j$ (the pushout of the two affine charts over $\operatorname{Spec} A$), for the element $\varpi_z$ of the stalk $\mathcal O_{X,z}$ obtained as the germ at $z$ of the image of $\varpi$ under the structure morphism $X \to \operatorname{Spec} A$ (`hϖz`) and lying in the maximal ideal of that stalk (`hz`), and for every point $y'$ of $\mathtt{XFin}\,A\,K\,j = \operatorname{Spec}(\mathtt{chartAlgFin}\,A\,K\,j)$ whose image under $\iota_{\mathrm{fin}}$ is $z$ (`hy'`) and which is supersingular in the same sense as above (`hss'`), the existence of: a complete discrete valuation domain $W$, a ring homomorphism $\sigma : A \to W$ with $\mathfrak m_W = (\sigma\varpi)$, power series $f,u,v \in W[[X_0,X_1]]$ with $u,v$ units and $f - (X_0X_1^q - X_0^qX_1) \in (X_0,X_1)^{q+2}$ (where $X_0X_1^q - X_0^qX_1$ is [`DrinfeldCurve.LocalChart.drinfeldForm q W`](def/DrinfeldCurve_LocalChart.html#L18)), and a ring isomorphism
--   $$e : \widehat{\mathcal O_{X,z}} \;\xrightarrow{\ \sim\ }\; S := W[[X_0,X_1]]/\bigl(C(\sigma(\varpi_t^{\,q+1}))\,v - f\,u\bigr)$$
--   from the adic completion of the stalk at $z$, subject to seven clauses. Write $\mathtt{toC}$ for the map from the stalk to its completion, $\mathtt{mkS}$ for the quotient map onto $S$, and $\mathtt{germY}$ for the canonical ring homomorphism from the chart algebra into $\mathcal O_{X,z}$ obtained from the germ at $z$ over the open image of $\iota_{\mathrm{fin}}$. The clauses are:
--
--   1. for every $a \in A$, the image of the germ of $a$ in the completion is carried by $e$ to the class of $C(\sigma a)$;
--
--   2. for every $\gamma \in \Gamma_0(M')$ and every $\tau \in \operatorname{Aut}_L(K)$ with [`ModularCurve.FullLevel.IsLevelAutAt L q ζ q (q ^ 2 * M') H₁ γ⁻¹ K τ`](def/ModularCurve_FullLevelLevelAutAt.html#L29), the automorphism $\tau$ maps the chart algebra into itself. (Here `IsLevelAutAt` for these parameters says: for every weight $k$, every pair of modular forms $f,g$ on $\Gamma_{H_1}(q^2M')$ of weight $k$ with integral $\mathsf q$-expansions $p_f,p_g$, $p_g$ having nonzero associated Laurent series, every $x \in K$ whose Laurent expansion is the coefficientwise image of $p_f/p_g$, and every ring homomorphism $\iota : L \to \mathbb C$ with $\iota(\zeta) = \exp(2\pi i/q)$, one has $\iota_*(\tau x) \cdot (g\mid_k \mathtt{conjElemN}\,q\,\gamma^{-1})^{\wedge} = (f\mid_k \mathtt{conjElemN}\,q\,\gamma^{-1})^{\wedge}$ as $\mathsf q$-expansions; so $\tau$ realises the action of $\gamma^{-1}$, conjugated at level $q$, on this field of modular functions.)
--
--   3. for every $\gamma \in \Gamma_0(M')$ with $\gamma_{11} \equiv 1 \pmod \ell$ and every such $\tau$, and for any proof that $\tau$ preserves the chart algebra, the induced endomorphism of the chart algebra is congruent to the identity modulo the prime $y'$, i.e. $\tau(a) - a \in y'$ for all $a$;
--
--   4. for every $\gamma \in \Gamma_0(M')$, every such $\tau$ preserving the chart algebra and acting trivially modulo $y'$, there exist a ring automorphism $\theta$ of $S$, an element $c \in W$ and a matrix $M \in \mathrm{M}_2(W)$ such that: $\theta$ is compatible with $\tau$ through $e \circ \mathtt{toC} \circ \mathtt{germY}$; $\theta$ fixes the classes of all constants $C(w)$, $w \in W$; for each $j' \in \{0,1\}$, $\theta(X_{j'}) - \sum_{i} C(M_{ij'})X_i$ lies in the square of the ideal generated by the classes of $X_0,X_1$; $c^{q+1} \equiv 1 \pmod{\mathfrak m_W}$; $M_{ij} \equiv c\,\gamma_{ij} \pmod{\mathfrak m_W}$ for all $i,j$; if $\gamma_{11} \equiv 1 \pmod \ell$ then $c \equiv 1 \pmod{\mathfrak m_W}$; and if $\gamma \in \Gamma(q)$ and $\tau$ is not the identity on $K$ then $c - 1 \notin \mathfrak m_W$;
--
--   5. for all integers $a_1,b_1,a_2,b_2$ and all prime ideals $P_1,P_2$ of $S$ such that each $P_i$ omits at least one of the classes of $X_0,X_1$, contains the class of $C(\sigma\varpi)$, and contains an element $C(a_i)X_0 + C(b_i)X_1 + h$ with $h \in (X_0,X_1)^2$, if $q \nmid a_1b_2 - a_2b_1$ then the contractions of $P_1$ and $P_2$ to the stalk along $e \circ \mathtt{toC}$ are distinct;
--
--   6. for every prime $P$ of $S$ omitting one of the classes of $X_0,X_1$, containing the class of $C(\sigma\varpi)$ and containing $C(1)X_0 + C(0)X_1 + h$ for some $h \in (X_0,X_1)^2$, and for every $a$ in the chart algebra: the image $\mathtt{toC}(\mathtt{germY}\,a)$ lies in $e^{-1}(P)$ if and only if every Laurent coefficient of $a$ lies in the image of $\mathfrak m_A$, i.e. for each $n \in \mathbb Z$ there is $m \in \mathfrak m_A$ with $\operatorname{coeff}_n(a) =$ the image of $m$ in $L$;
--
--   7. the Laurent series [`ModularCurve.jqNModC L q`](def/ModularCurve_JqCoeff.html#L18) (the series $\mathtt{qExpand}\,L\,q$ applied to `jqModC L`) lies in $K$ and in the chart algebra, and there are $a_0 \in A$ with the difference of the corresponding chart-algebra element and $a_0$ in $y'$, an integer $e_0 \geq 1$, and $h \in (X_0,X_1)^{e_0}$ such that (a) for all $a,b \in W$ with at least one of $a,b$ a unit and $a^qb - ab^q \in \mathfrak m_W$, the sum $\sum_{i=0}^{e_0} \operatorname{coeff}_{(i,\,e_0-i)}(h)\,a^i b^{\,e_0-i}$ is a unit of $W$, and (b) $e$ carries the image in the completion of the germ of that difference to the class of $h$ in $S$.
--
--   **The chosen point and witness.** There are then fixed: a point $z$ of $X$ together with $\varpi_z$, `hϖz`, `hz` as above, a point $y'$ of $\mathtt{XFin}$ with $\iota_{\mathrm{fin}}(y') = z$ (`hy'`), its supersingularity `hss'`, and the identification $y' = y$ (`hy'y`); and a single witness $W_1$, a complete discrete valuation domain, with $\sigma_1 : A \to W_1$, $\mathfrak m_{W_1} = (\sigma_1\varpi)$ (`hσ₁`), series $f_1,u_1,v_1$ with $u_1,v_1$ units (`hu₁`, `hv₁`) and $f_1 - (X_0X_1^q - X_0^qX_1) \in (X_0,X_1)^{q+2}$ (`hf₁`), and an isomorphism $e_1$ from the adic completion of $\mathcal O_{X,z}$ onto $W_1[[X_0,X_1]]/(C(\sigma_1(\varpi_t^{\,q+1}))v_1 - f_1u_1)$, for which the hypothesis `hW₁` asserts exactly the same seven clauses (1)–(7) listed above, with $W,\sigma,f,u,v,e$ replaced by $W_1,\sigma_1,f_1,u_1,v_1,e_1$.
--
--   **Conclusion.** Let $\gamma \in \mathrm{SL}_2(\mathbb Z)$ with $\gamma \in \Gamma(q)$ (`hγq`) and $\gamma \in \Gamma_0(M')$ (`hγ`), let $\nu$ be an $L$-algebra automorphism of $K$ with [`ModularCurve.FullLevel.IsLevelAutAt L q ζ q (q ^ 2 * M') H₁ γ⁻¹ K ν`](def/ModularCurve_FullLevelLevelAutAt.html#L29) (`hν`), and let $a$ be an element of the chart algebra $\mathtt{chartAlgFin}\,A\,K\,j$. Then
--   $$\bigl(\forall n \in \mathbb Z,\ \exists m \in \mathfrak m_A,\ \operatorname{coeff}_n(a) = \text{image of } m \text{ in } L\bigr) \iff \bigl(\forall n \in \mathbb Z,\ \exists m \in \mathfrak m_A,\ \operatorname{coeff}_n(\nu(a)) = \text{image of } m \text{ in } L\bigr),$$
--   where the coefficients are those of the Laurent expansions in $L((\mathsf q))$ of $a$ and of $\nu(a)$ viewed in $K$. In words: the condition that all $\mathsf q$-expansion coefficients of an element of the chart algebra lie in the maximal ideal of $A$ is invariant under the level automorphism attached to $\gamma^{-1}$ for $\gamma \in \Gamma(q) \cap \Gamma_0(M')$.
--
--   The condition appearing on both sides of the equivalence cuts out the branch, through the supersingular point considered, along which all $\mathsf q$-expansion coefficients are $\varpi$-integrally small; the statement says that this branch is stable under the automorphisms of the modular function field coming from $\Gamma(q) \cap \Gamma_0(M')$. It is the $\Gamma_1(\ell)$-diamond form of the argument, valid for all primes $q$ (including $q \in \{2,3\}$), with the auxiliary full level replaced by the condition $\gamma_{11} \equiv 1 \bmod \ell$ for a prime $\ell \equiv 11 \bmod 12$ dividing $M'$, and it feeds the comparison of Igusa valuations in [`ModularCurve.FullLevel.AuxLevelOne.forall_mem_iff_map_mem_igusaValuation_of_isLevelAutAt_gamma_of_drinfeldChartWitness_of_dvd`](thm.html#ModularCurve.FullLevel.AuxLevelOne.forall_mem_iff_map_mem_igusaValuation_of_isLevelAutAt_gamma_of_drinfeldChartWitness_of_dvd).
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_ModularCurve_FullLevel_AuxLevelOne_forall_coeff_mem_maximalIdeal_iff_of_isLevelAutAt_gamma_of_drinfeldChartWitness_of_dvd.lean

import Mathlib
import Definitions.hex_bd.hex_ae.Def_AlgebraicCurve_TwoChartIntegralModel
import Definitions.hex_a9.hex_73.Def_ModularCurve_X1
import Definitions.hex_40.hex_81.Def_ModularCurve_SupersingularModuli
import Definitions.hex_20.hex_cd.Def_ModularCurve_FullLevelJacobian
import Definitions.hex_74.hex_5d.Def_DrinfeldCurve_CoordRing
import Definitions.hex_11.hex_cd.Def_DrinfeldCurve_LocalChart
import Definitions.hex_67.hex_97.Def_ModularCurve_FullLevelLevelAutAt
import Definitions.hex_97.hex_cb.Def_ModularCurve_UVCrossingModel
import Definitions.hex_34.hex_d1.Def_AlgebraicCurve_ConstantReduction
import Definitions.hex_21.hex_e2.Def_ModularCurve_JqCoeff

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry IsLocalRing AlgebraicCurve.TwoChartIntegralModel

open scoped MatrixGroups

theorem ModularCurve.FullLevel.AuxLevelOne.forall_coeff_mem_maximalIdeal_iff_of_isLevelAutAt_gamma_of_drinfeldChartWitness_of_dvd
    (q : ℕ) [Fact q.Prime] (M' : ℕ) [NeZero M'] (hqM' : ¬ q ∣ M')

    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ12 : ℓ % 12 = 11) (hℓM' : ℓ ∣ M')
    (L : Type) [Field L] [CharZero L]
    (ζ : L) (hζ : IsPrimitiveRoot ζ q)

    (hι : ∃ ι : L →+* ℂ, ι ζ = Complex.exp (2 * Real.pi * Complex.I / q))
    (H₁ : Subgroup (ZMod (q ^ 2 * M'))ˣ)
    (hH₁ : H₁ = ModularCurve.FullLevel.levelH q M' ⊓ (ZMod.unitsMap (Dvd.dvd.mul_left hℓM' (q ^ 2))).ker)
    (K : IntermediateField L (LaurentSeries L))
    (hK : K = ModularCurve.laurentBaseChange L (ModularCurve.xHFunctionField (q ^ 2 * M') H₁))
    (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra A L] [IsFractionRing A L]
    [HenselianLocalRing A] [IsAlgClosed (ResidueField A)]
    (hAq : (q : A) ∈ maximalIdeal A) (hζA : ∃ x : A, algebraMap A L x = ζ)
    [Algebra A ↥K] [IsScalarTower A L ↥K]
    (j : ↥K) (hj : ((j : LaurentSeries L)) = ModularCurve.coeffEmb L ModularCurve.jq) [Fact (j ≠ 0)]
    (ϖ : A) (hϖ : maximalIdeal A = Ideal.span {ϖ})

    (ϖt : A) (hϖt : ∃ u : A, IsUnit u ∧ ϖt ^ (q ^ 2 - 1) = (q : A) * u)

    (y : Ideal ↥(chartAlgFin A (↥K) j)) (hy : y.IsMaximal) (hϖy : algebraMap A ↥(chartAlgFin A (↥K) j) ϖ ∈ y)
    (hss : ∀ (Ω : Type) [Field Ω] [CharP Ω q] [IsAlgClosed Ω] [DecidableEq Ω]
      (φ : ↥(chartAlgFin A (↥K) j) →+* Ω), RingHom.ker φ = y → φ (jChartFin A (↥K) j) ∈ ModularCurve.ssJSet q Ω)

    (hArig : ∀ (z : ↥(AlgebraicCurve.TwoChartIntegralModel A (↥K) j))
        (ϖz : (AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z)
        (hϖz : ϖz = ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.germ ⊤ z trivial).hom
          (((AlgebraicCurve.TwoChartIntegralModel.toBase A (↥K) j).appTop).hom
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom ϖ)))
        (hz : ϖz ∈ IsLocalRing.maximalIdeal ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z))
        (y' : ↥(AlgebraicCurve.TwoChartIntegralModel.XFin A (↥K) j))
        (hy' : (AlgebraicCurve.TwoChartIntegralModel.ιFin A (↥K) j).base y' = z)
        (hss' : ∀ (Ω : Type) [Field Ω] [CharP Ω q] [IsAlgClosed Ω] [DecidableEq Ω]
          (φ : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) →+* Ω),
          RingHom.ker φ = y'.asIdeal →
            φ (AlgebraicCurve.TwoChartIntegralModel.jChartFin A (↥K) j) ∈ ModularCurve.ssJSet q Ω),
      ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W)
        (_ : IsAdicComplete (IsLocalRing.maximalIdeal W) W) (σ : A →+* W)
        (_ : IsLocalRing.maximalIdeal W = Ideal.span {σ ϖ})
        (f u v : MvPowerSeries (Fin 2) W) (_ : IsUnit u) (_ : IsUnit v)
        (_ : f - DrinfeldCurve.LocalChart.drinfeldForm q W ∈
          (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) W), MvPowerSeries.X 1}) ^ (q + 2))
        (e : AdicCompletion (IsLocalRing.maximalIdeal ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z)) ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z) ≃+*
          MvPowerSeries (Fin 2) W ⧸ Ideal.span {MvPowerSeries.C (σ (ϖt ^ (q + 1))) * v - f * u}),

        let STK := ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z)
        let CMP := (AdicCompletion (IsLocalRing.maximalIdeal ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z)) ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z))
        let toC : STK →+* CMP := algebraMap STK CMP
        let S := (MvPowerSeries (Fin 2) W ⧸ Ideal.span {MvPowerSeries.C (σ (ϖt ^ (q + 1))) * v - f * u})
        let mkS : MvPowerSeries (Fin 2) W →+* S := Ideal.Quotient.mk (Ideal.span {MvPowerSeries.C (σ (ϖt ^ (q + 1))) * v - f * u})
        let germY : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) →+* STK :=
          ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.germ
              ((AlgebraicCurve.TwoChartIntegralModel.ιFin A (↥K) j) ''ᵁ ⊤) z ⟨y', trivial, hy'⟩).hom.comp
            ((((AlgebraicCurve.TwoChartIntegralModel.ιFin A (↥K) j).appIso ⊤).inv.hom).comp
              (Scheme.ΓSpecIso (CommRingCat.of ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j))).inv.hom)

        (∀ a : A, e (algebraMap ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z)
              (AdicCompletion (IsLocalRing.maximalIdeal ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z)) ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z))
            (((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.germ ⊤ z trivial).hom
              (((AlgebraicCurve.TwoChartIntegralModel.toBase A (↥K) j).appTop).hom
                ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a)))) =
          Ideal.Quotient.mk _ (MvPowerSeries.C (σ a))) ∧

        (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 M' →
          ∀ τ : ↥K ≃ₐ[L] ↥K, ModularCurve.FullLevel.IsLevelAutAt L q ζ q (q ^ 2 * M') H₁ γ⁻¹ K τ →
            ∀ a : ↥K, a ∈ (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) →
              τ a ∈ (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)) ∧

        (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 M' → ((γ 1 1 : ℤ) : ZMod ℓ) = 1 →
          ∀ τ : ↥K ≃ₐ[L] ↥K, ModularCurve.FullLevel.IsLevelAutAt L q ζ q (q ^ 2 * M') H₁ γ⁻¹ K τ →
            ∀ hpres : (∀ a : ↥K, a ∈ (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) →
                τ a ∈ (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)),
              ∀ a : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j),
                (((τ : ↥K →+* ↥K).restrict (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)
                (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) hpres) a : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)) - a ∈ y'.asIdeal) ∧

        (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 M' →
          ∀ τ : ↥K ≃ₐ[L] ↥K, ModularCurve.FullLevel.IsLevelAutAt L q ζ q (q ^ 2 * M') H₁ γ⁻¹ K τ →
            ∀ hpres : (∀ a : ↥K, a ∈ (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) →
                τ a ∈ (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)),
              (∀ a : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j),
                (((τ : ↥K →+* ↥K).restrict (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)
                (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) hpres) a : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)) - a ∈ y'.asIdeal) →
                ∃ (θ : S ≃+* S) (c : W) (M : Matrix (Fin 2) (Fin 2) W),

                  (∀ a : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j),
                    θ (e (toC (germY a))) = e (toC (germY (((τ : ↥K →+* ↥K).restrict (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)
                (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) hpres) a)))) ∧

                  (∀ w : W, θ (mkS (MvPowerSeries.C w)) = mkS (MvPowerSeries.C w)) ∧

                  (∀ jj : Fin 2, θ (mkS (MvPowerSeries.X jj)) -
                      mkS (∑ ii : Fin 2, MvPowerSeries.C (M ii jj) * MvPowerSeries.X ii) ∈
                    (Ideal.span {mkS (MvPowerSeries.X 0), mkS (MvPowerSeries.X 1)}) ^ 2) ∧
                  (c ^ (q + 1) - 1 ∈ IsLocalRing.maximalIdeal W) ∧
                  (∀ ii jj : Fin 2, M ii jj - c * ((γ ii jj : ℤ) : W) ∈ IsLocalRing.maximalIdeal W) ∧
                  (((γ 1 1 : ℤ) : ZMod ℓ) = 1 → c - 1 ∈ IsLocalRing.maximalIdeal W) ∧

                  (γ ∈ CongruenceSubgroup.Gamma q → (¬ ∀ k : ↥K, τ k = k) → c - 1 ∉ IsLocalRing.maximalIdeal W)) ∧

        (∀ (a₁ b₁ a₂ b₂ : ℤ) (P₁ P₂ : Ideal S), P₁.IsPrime → P₂.IsPrime →

          (mkS (MvPowerSeries.X 0) ∉ P₁ ∨ mkS (MvPowerSeries.X 1) ∉ P₁) →
          (mkS (MvPowerSeries.X 0) ∉ P₂ ∨ mkS (MvPowerSeries.X 1) ∉ P₂) →
          mkS (MvPowerSeries.C (σ ϖ)) ∈ P₁ → mkS (MvPowerSeries.C (σ ϖ)) ∈ P₂ →
          (∃ h ∈ (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) W), MvPowerSeries.X 1}) ^ 2,
              mkS (MvPowerSeries.C ((a₁ : ℤ) : W) * MvPowerSeries.X 0 + MvPowerSeries.C ((b₁ : ℤ) : W) * MvPowerSeries.X 1 + h)
                ∈ P₁) →
          (∃ h ∈ (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) W), MvPowerSeries.X 1}) ^ 2,
              mkS (MvPowerSeries.C ((a₂ : ℤ) : W) * MvPowerSeries.X 0 + MvPowerSeries.C ((b₂ : ℤ) : W) * MvPowerSeries.X 1 + h)
                ∈ P₂) →
          ¬ ((q : ℤ) ∣ a₁ * b₂ - a₂ * b₁) →
            Ideal.comap ((e : CMP →+* S).comp toC) P₁ ≠ Ideal.comap ((e : CMP →+* S).comp toC) P₂) ∧

        (∀ P : Ideal S, P.IsPrime → (mkS (MvPowerSeries.X 0) ∉ P ∨ mkS (MvPowerSeries.X 1) ∉ P) →
          mkS (MvPowerSeries.C (σ ϖ)) ∈ P →
          (∃ h ∈ (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) W), MvPowerSeries.X 1}) ^ 2,
              mkS (MvPowerSeries.C (1 : W) * MvPowerSeries.X 0 + MvPowerSeries.C (0 : W) * MvPowerSeries.X 1 + h) ∈ P) →
          ∀ a : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j),
            toC (germY a) ∈ Ideal.comap (e : CMP →+* S) P ↔
              ∀ n : ℤ, ∃ m ∈ IsLocalRing.maximalIdeal A,
                (((a : ↥K) : LaurentSeries L).coeff n) = algebraMap A L m) ∧

        (∃ (hjK : ModularCurve.jqNModC L q ∈ K)
           (hjC : (⟨ModularCurve.jqNModC L q, hjK⟩ : ↥K) ∈ AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)
           (a₀ : A) (_ : (⟨(⟨ModularCurve.jqNModC L q, hjK⟩ : ↥K), hjC⟩ : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)) -
              algebraMap A ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) a₀ ∈ y'.asIdeal)
           (e₀ : ℕ) (_ : 1 ≤ e₀) (h : MvPowerSeries (Fin 2) W)
           (_ : h ∈ (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) W), MvPowerSeries.X 1}) ^ e₀),
           (∀ a b : W, (a ∉ IsLocalRing.maximalIdeal W ∨ b ∉ IsLocalRing.maximalIdeal W) →
              a ^ q * b - a * b ^ q ∈ IsLocalRing.maximalIdeal W →
              IsUnit (∑ i ∈ Finset.range (e₀ + 1),
                MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) (e₀ - i)) h * a ^ i * b ^ (e₀ - i))) ∧
           (e : CMP →+* S) (toC (germY ((⟨(⟨ModularCurve.jqNModC L q, hjK⟩ : ↥K), hjC⟩ : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)) -
              algebraMap A ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) a₀))) = mkS h))
    (z : ↥(AlgebraicCurve.TwoChartIntegralModel A (↥K) j))
        (ϖz : (AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z)
        (hϖz : ϖz = ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.germ ⊤ z trivial).hom
          (((AlgebraicCurve.TwoChartIntegralModel.toBase A (↥K) j).appTop).hom
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom ϖ)))
        (hz : ϖz ∈ IsLocalRing.maximalIdeal ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z))
        (y' : ↥(AlgebraicCurve.TwoChartIntegralModel.XFin A (↥K) j))
        (hy' : (AlgebraicCurve.TwoChartIntegralModel.ιFin A (↥K) j).base y' = z)
        (hss' : ∀ (Ω : Type) [Field Ω] [CharP Ω q] [IsAlgClosed Ω] [DecidableEq Ω]
          (φ : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) →+* Ω),
          RingHom.ker φ = y'.asIdeal →
            φ (AlgebraicCurve.TwoChartIntegralModel.jChartFin A (↥K) j) ∈ ModularCurve.ssJSet q Ω)
    (hy'y : y'.asIdeal = y)
      (W₁ : Type) [CommRing W₁] [IsDomain W₁] [IsDiscreteValuationRing W₁]
        [IsAdicComplete (IsLocalRing.maximalIdeal W₁) W₁] (σ₁ : A →+* W₁)
        (hσ₁ : IsLocalRing.maximalIdeal W₁ = Ideal.span {σ₁ ϖ})
        (f₁ u₁ v₁ : MvPowerSeries (Fin 2) W₁) (hu₁ : IsUnit u₁) (hv₁ : IsUnit v₁)
        (hf₁ : f₁ - DrinfeldCurve.LocalChart.drinfeldForm q W₁ ∈
          (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) W₁), MvPowerSeries.X 1}) ^ (q + 2))
        (e₁ : AdicCompletion (IsLocalRing.maximalIdeal ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z)) ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z) ≃+*
          MvPowerSeries (Fin 2) W₁ ⧸ Ideal.span {MvPowerSeries.C (σ₁ (ϖt ^ (q + 1))) * v₁ - f₁ * u₁})

    (hW₁ :
        let STK := ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z)
        let CMP := (AdicCompletion (IsLocalRing.maximalIdeal ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z)) ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z))
        let toC : STK →+* CMP := algebraMap STK CMP
        let S := (MvPowerSeries (Fin 2) W₁ ⧸ Ideal.span {MvPowerSeries.C (σ₁ (ϖt ^ (q + 1))) * v₁ - f₁ * u₁})
        let mkS : MvPowerSeries (Fin 2) W₁ →+* S := Ideal.Quotient.mk (Ideal.span {MvPowerSeries.C (σ₁ (ϖt ^ (q + 1))) * v₁ - f₁ * u₁})
        let germY : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) →+* STK :=
          ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.germ
              ((AlgebraicCurve.TwoChartIntegralModel.ιFin A (↥K) j) ''ᵁ ⊤) z ⟨y', trivial, hy'⟩).hom.comp
            ((((AlgebraicCurve.TwoChartIntegralModel.ιFin A (↥K) j).appIso ⊤).inv.hom).comp
              (Scheme.ΓSpecIso (CommRingCat.of ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j))).inv.hom)

        (∀ a : A, e₁ (algebraMap ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z)
              (AdicCompletion (IsLocalRing.maximalIdeal ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z)) ((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.stalk z))
            (((AlgebraicCurve.TwoChartIntegralModel A (↥K) j).presheaf.germ ⊤ z trivial).hom
              (((AlgebraicCurve.TwoChartIntegralModel.toBase A (↥K) j).appTop).hom
                ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a)))) =
          Ideal.Quotient.mk _ (MvPowerSeries.C (σ₁ a))) ∧

        (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 M' →
          ∀ τ : ↥K ≃ₐ[L] ↥K, ModularCurve.FullLevel.IsLevelAutAt L q ζ q (q ^ 2 * M') H₁ γ⁻¹ K τ →
            ∀ a : ↥K, a ∈ (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) →
              τ a ∈ (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)) ∧

        (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 M' → ((γ 1 1 : ℤ) : ZMod ℓ) = 1 →
          ∀ τ : ↥K ≃ₐ[L] ↥K, ModularCurve.FullLevel.IsLevelAutAt L q ζ q (q ^ 2 * M') H₁ γ⁻¹ K τ →
            ∀ hpres : (∀ a : ↥K, a ∈ (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) →
                τ a ∈ (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)),
              ∀ a : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j),
                (((τ : ↥K →+* ↥K).restrict (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)
                (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) hpres) a : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)) - a ∈ y'.asIdeal) ∧

        (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 M' →
          ∀ τ : ↥K ≃ₐ[L] ↥K, ModularCurve.FullLevel.IsLevelAutAt L q ζ q (q ^ 2 * M') H₁ γ⁻¹ K τ →
            ∀ hpres : (∀ a : ↥K, a ∈ (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) →
                τ a ∈ (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)),
              (∀ a : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j),
                (((τ : ↥K →+* ↥K).restrict (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)
                (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) hpres) a : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)) - a ∈ y'.asIdeal) →
                ∃ (θ : S ≃+* S) (c : W₁) (M : Matrix (Fin 2) (Fin 2) W₁),

                  (∀ a : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j),
                    θ (e₁ (toC (germY a))) = e₁ (toC (germY (((τ : ↥K →+* ↥K).restrict (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)
                (AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) hpres) a)))) ∧

                  (∀ w : W₁, θ (mkS (MvPowerSeries.C w)) = mkS (MvPowerSeries.C w)) ∧

                  (∀ jj : Fin 2, θ (mkS (MvPowerSeries.X jj)) -
                      mkS (∑ ii : Fin 2, MvPowerSeries.C (M ii jj) * MvPowerSeries.X ii) ∈
                    (Ideal.span {mkS (MvPowerSeries.X 0), mkS (MvPowerSeries.X 1)}) ^ 2) ∧
                  (c ^ (q + 1) - 1 ∈ IsLocalRing.maximalIdeal W₁) ∧
                  (∀ ii jj : Fin 2, M ii jj - c * ((γ ii jj : ℤ) : W₁) ∈ IsLocalRing.maximalIdeal W₁) ∧
                  (((γ 1 1 : ℤ) : ZMod ℓ) = 1 → c - 1 ∈ IsLocalRing.maximalIdeal W₁) ∧

                  (γ ∈ CongruenceSubgroup.Gamma q → (¬ ∀ k : ↥K, τ k = k) → c - 1 ∉ IsLocalRing.maximalIdeal W₁)) ∧

        (∀ (a₁ b₁ a₂ b₂ : ℤ) (P₁ P₂ : Ideal S), P₁.IsPrime → P₂.IsPrime →

          (mkS (MvPowerSeries.X 0) ∉ P₁ ∨ mkS (MvPowerSeries.X 1) ∉ P₁) →
          (mkS (MvPowerSeries.X 0) ∉ P₂ ∨ mkS (MvPowerSeries.X 1) ∉ P₂) →
          mkS (MvPowerSeries.C (σ₁ ϖ)) ∈ P₁ → mkS (MvPowerSeries.C (σ₁ ϖ)) ∈ P₂ →
          (∃ h ∈ (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) W₁), MvPowerSeries.X 1}) ^ 2,
              mkS (MvPowerSeries.C ((a₁ : ℤ) : W₁) * MvPowerSeries.X 0 + MvPowerSeries.C ((b₁ : ℤ) : W₁) * MvPowerSeries.X 1 + h)
                ∈ P₁) →
          (∃ h ∈ (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) W₁), MvPowerSeries.X 1}) ^ 2,
              mkS (MvPowerSeries.C ((a₂ : ℤ) : W₁) * MvPowerSeries.X 0 + MvPowerSeries.C ((b₂ : ℤ) : W₁) * MvPowerSeries.X 1 + h)
                ∈ P₂) →
          ¬ ((q : ℤ) ∣ a₁ * b₂ - a₂ * b₁) →
            Ideal.comap ((e₁ : CMP →+* S).comp toC) P₁ ≠ Ideal.comap ((e₁ : CMP →+* S).comp toC) P₂) ∧

        (∀ P : Ideal S, P.IsPrime → (mkS (MvPowerSeries.X 0) ∉ P ∨ mkS (MvPowerSeries.X 1) ∉ P) →
          mkS (MvPowerSeries.C (σ₁ ϖ)) ∈ P →
          (∃ h ∈ (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) W₁), MvPowerSeries.X 1}) ^ 2,
              mkS (MvPowerSeries.C (1 : W₁) * MvPowerSeries.X 0 + MvPowerSeries.C (0 : W₁) * MvPowerSeries.X 1 + h) ∈ P) →
          ∀ a : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j),
            toC (germY a) ∈ Ideal.comap (e₁ : CMP →+* S) P ↔
              ∀ n : ℤ, ∃ m ∈ IsLocalRing.maximalIdeal A,
                (((a : ↥K) : LaurentSeries L).coeff n) = algebraMap A L m) ∧

        (∃ (hjK : ModularCurve.jqNModC L q ∈ K)
           (hjC : (⟨ModularCurve.jqNModC L q, hjK⟩ : ↥K) ∈ AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)
           (a₀ : A) (_ : (⟨(⟨ModularCurve.jqNModC L q, hjK⟩ : ↥K), hjC⟩ : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)) -
              algebraMap A ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) a₀ ∈ y'.asIdeal)
           (e₀ : ℕ) (_ : 1 ≤ e₀) (h : MvPowerSeries (Fin 2) W₁)
           (_ : h ∈ (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) W₁), MvPowerSeries.X 1}) ^ e₀),
           (∀ a b : W₁, (a ∉ IsLocalRing.maximalIdeal W₁ ∨ b ∉ IsLocalRing.maximalIdeal W₁) →
              a ^ q * b - a * b ^ q ∈ IsLocalRing.maximalIdeal W₁ →
              IsUnit (∑ i ∈ Finset.range (e₀ + 1),
                MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) (e₀ - i)) h * a ^ i * b ^ (e₀ - i))) ∧
           (e₁ : CMP →+* S) (toC (germY ((⟨(⟨ModularCurve.jqNModC L q, hjK⟩ : ↥K), hjC⟩ : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j)) -
              algebraMap A ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin A (↥K) j) a₀))) = mkS h))
    (γ : SL(2, ℤ)) (hγq : γ ∈ CongruenceSubgroup.Gamma q) (hγ : γ ∈ CongruenceSubgroup.Gamma0 M')
    (ν : ↥K ≃ₐ[L] ↥K)
    (hν : ModularCurve.FullLevel.IsLevelAutAt L q ζ q (q ^ 2 * M') H₁ γ⁻¹ K ν)
    (a : ↥(chartAlgFin A (↥K) j)) :
    (∀ n : ℤ, ∃ m ∈ IsLocalRing.maximalIdeal A, (((a : ↥K) : LaurentSeries L).coeff n) = algebraMap A L m) ↔
    (∀ n : ℤ, ∃ m ∈ IsLocalRing.maximalIdeal A, (((ν (a : ↥K) : ↥K) : LaurentSeries L).coeff n) = algebraMap A L m) := by sorry
