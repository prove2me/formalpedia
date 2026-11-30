-- Prove2me | Theorems.hex_15.hex_5e.Thm_LanglandsTunnell_CubicInduction_exists_isAdmissibleTwist_archZeta30_jacquetVector3_ne_zero_of_detPow_blockQuadratic_colHarmonicTwo_gaussian3_of_weightZero
-- name    : LanglandsTunnell.CubicInduction.exists_isAdmissibleTwist_archZeta30_jacquetVector3_ne_zero_of_detPow_blockQuadratic_colHarmonicTwo_gaussian3_of_weightZero
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:30:04.547556+00:00
-- url     : https://prove2.me/theorems/155e238a-aec7-586f-b0ec-f8ae30fe82fc
-- title:
--   Non-vanishing archimedean zeta integral for the weight-zero quadratic section
-- statement:
--   Let $K$ be a number field with $[K:\mathbb{Q}]=3$ and let $\mu\colon(\mathbb{A}_K)^\times\to\mathbb{C}^\times$ be an admissible twist, that is, a continuous unitary character trivial on $K^\times$, whose archimedean local component at a real place $w$ is $x\mapsto\|x\|^{\mathrm{mult}(w)\,u_R(w)}(x/\|x\|)^{a_R(w)}$ with $a_R(w)\in\mathbb{Z}/2$, and at a complex place $w$ is $x\mapsto\|x\|^{\mathrm{mult}(w)\,u_C(w)}(x/\|x\|)^{k_C(w)}$ with $k_C(w)\in\mathbb{Z}$. Let $\omega$ be a character of $(\mathbb{A}_\mathbb{Q})^\times$ whose real archimedean component has exponent $\sum_w u_R(w)+\sum_w 2u_C(w)$ and integer parameter $\sum_w a_R(w)+\sum_w(k_C(w)+1)$, and let $E$ be a monoid homomorphism from the infinite ideles of $\mathbb{Q}$ to the ideles with infinite part the identity and finite part $1$. Let $a\in\mathbb{Q}$, $a\neq0$, with a unit $a_\infty$ of the infinite adeles lying over $a$, and let $\psi_\infty(x)=\psi_{\mathrm{arch}}(ax)$; let $\nu_{\mathrm{add}}$ be $|a|^{1/2}$ times the transport of Lebesgue measure to the infinite adeles, and $\nu_{\mathrm{mul}}$ a Haar measure on the infinite idele units. Let $w_0$ be a real place of $K$, and let $P_2$ be a real archimedean parameter which is either $\mathrm{principal}(u_R(w_1),a_R(w_1),u_R(w_2),a_R(w_2))$ for the two further real places $w_1\ne w_2$ exhausting the places of $K$ together with $w_0$, or, when the places of $K$ are $w_0$ and a complex place $w_C$, either $\mathrm{discrete}(u_C(w_C),|k_C(w_C)|)$ if $k_C(w_C)\ne0$ or $\mathrm{principal}(u_C(w_C),0,u_C(w_C),1)$ if $k_C(w_C)=0$. Let $D$ be an archimedean Whittaker datum of type $P_2$, whose function $W$ transforms under right translation by the subgroup $\mathrm{rowIsometrySubgroup}_0(\mathbb{R})$ by the character $\mathrm{archWeightChar}_\mathbb{R}\,k_0$, which is a Casimir eigenfunction with eigenvalue $P_2.\mathrm{laplaceEigenvalue}$ on invertible matrices and is not identically zero; assume the normalisation that $k_0\in\{0,1\}$ with $k_0\equiv a_1+a_2$ when $P_2=\mathrm{principal}(u_1,a_1,u_2,a_2)$ and $k_0=m+1$ when $P_2=\mathrm{discrete}(u,m)$, and assume $k_0=0$. Let $\delta\in\{0,1\}$ satisfy $\delta\equiv a_R(w_0)+a_1+1$ in $\mathbb{Z}/2$ whenever $P_2=\mathrm{principal}(u_1,a_1,u_2,a_2)$, and let $S$ be the Schwartz section on real $2\times3$ matrices given by $S(M)=(M_{00}M_{11}-M_{01}M_{10})^{\delta}\bigl((M_{00}+iM_{10})^2+(M_{01}+iM_{11})^2\bigr)(M_{02}-iM_{12})^2\exp\bigl(-\pi\sum_{i,b}M_{ib}^2\bigr)$. Then there exist an admissible twist $\sigma$ of $\mathbb{Q}$ and $s\in\mathbb{C}$ such that the archimedean $GL_3\times GL_1$ zeta integral $\mathrm{archZeta30}$ of the Jacquet vector $\mathrm{jacquetVector3}\,D\,u_R(w_0)\,a_R(w_0)\,a\,\psi_\infty\,S$ against $\sigma\circ E$, formed with respect to $\nu_{\mathrm{mul}}$ at the identity element of $GL_3$, is non-zero at $s$.
--
--   This is the non-vanishing input, in the weight-zero case with the determinant-power times block-quadratic times column-harmonic-squared section, for the archimedean $GL_3\times GL_1$ zeta integral of the Jacquet vector attached to a cubic field; it supplies the clause asserting that the unfolded archimedean integral is not identically zero. It feeds the Rankin–Selberg statement [`LanglandsTunnell.RankinSelberg.exists_mem_polyGauss3_iotaWeight_archZeta30_ne_zero_unfoldedTorusPair_and_dualTorusPair_eq_gammaFactor_of_archWhittakerDatum_of_isCasimirEigen_of_not_weightOne`](thm.html#LanglandsTunnell.RankinSelberg.exists_mem_polyGauss3_iotaWeight_archZeta30_ne_zero_unfoldedTorusPair_and_dualTorusPair_eq_gammaFactor_of_archWhittakerDatum_of_isCasimirEigen_of_not_weightOne), used in the converse-theorem route to Langlands–Tunnell.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_LanglandsTunnell_CubicInduction_exists_isAdmissibleTwist_archZeta30_jacquetVector3_ne_zero_of_detPow_blockQuadratic_colHarmonicTwo_gaussian3_of_weightZero.lean

import Definitions.hex_29.hex_b7.Def_LanglandsTunnell_CubicInduction_MirabolicMajorant
import Definitions.hex_d8.hex_95.Def_LanglandsTunnell_CubicLambda
import Definitions.hex_7a.hex_44.Def_LanglandsTunnell_CubicInduction_ArchZeta31
import Definitions.hex_94.hex_dc.Def_LanglandsTunnell_HeckeTate
import Definitions.hex_2a.hex_4f.Def_M4aHerbrand_SIdeleClassGroup
import Definitions.hex_ef.hex_5e.Def_RatIdele_Normalizer
import Definitions.hex_eb.hex_4f.Def_LanglandsTunnell_ArchBaseChange
import Definitions.hex_9c.hex_94.Def_LanglandsTunnell_RSCarrierSplit
import Definitions.hex_33.hex_c0.Def_LanglandsTunnell_RSCarrier
import Definitions.hex_de.hex_1a.Def_LanglandsTunnell_CubicInduction_ArchCentre3
import Definitions.hex_46.hex_14.Def_LanglandsTunnell_CubicInduction_JacquetVector3
import Definitions.hex_23.hex_8f.Def_LanglandsTunnell_ArchCasimirCompanion
import Definitions.hex_f3.hex_bd.Def_AutomorphicForm_ArchWeightChar

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open IsDedekindDomain NumberField AutomorphicForm LanglandsTunnell LanglandsTunnell.Converse
open NumberField.TateGlobal NumberField.AdelicLevel NumberField.AdelicBox NumberField.InfinitePlace.Completion
open LanglandsTunnell.RankinSelberg LanglandsTunnell.CubicInduction LanglandsTunnell.CubicLambda MeasureTheory
open scoped nonZeroDivisors
attribute [local instance] NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_glBorel

open scoped Classical in

theorem LanglandsTunnell.CubicInduction.exists_isAdmissibleTwist_archZeta30_jacquetVector3_ne_zero_of_detPow_blockQuadratic_colHarmonicTwo_gaussian3_of_weightZero
    (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3)
    (μ : (AdeleRing (𝓞 K) K)ˣ →* ℂˣ) (hμ : IsAdmissibleTwist K μ)
    (uR : ∀ w : InfinitePlace K, w.IsReal → ℂ) (aR : ∀ w : InfinitePlace K, w.IsReal → ZMod 2)
    (uC : ∀ w : InfinitePlace K, w.IsComplex → ℂ) (kC : ∀ w : InfinitePlace K, w.IsComplex → ℤ)
    (huR : ∀ w, ∀ hw : w.IsReal, IsArchCompAt K μ w (uR w hw) ((aR w hw).val : ℤ))
    (huC : ∀ w, ∀ hw : w.IsComplex, IsArchCompAt K μ w (uC w hw) (kC w hw))
    (ω : (AdeleRing (𝓞 ℚ) ℚ)ˣ →* ℂˣ)
    (hω : ∀ v : InfinitePlace ℚ, v.IsReal →
      IsArchCompAt ℚ ω v
        ((∑ᶠ (w) (hw : w.IsReal), uR w hw) + (∑ᶠ (w) (hw : w.IsComplex), 2 * uC w hw))
        ((∑ᶠ (w) (hw : w.IsReal), ((aR w hw).val : ℤ)) + (∑ᶠ (w) (hw : w.IsComplex), (kC w hw + 1))))
    (E : (InfiniteAdeleRing ℚ)ˣ →* (AdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hE : ∀ u : (InfiniteAdeleRing ℚ)ˣ,
      M4aHerbrand.infPart (E u) = u ∧ RatIdele.finPart (E u) = 1)
    (a : ℚ) (aInf : (InfiniteAdeleRing ℚ)ˣ)
    (haInf : (aInf : InfiniteAdeleRing ℚ) = algebraMap ℚ (InfiniteAdeleRing ℚ) a)
    (psiInf : AddChar (InfiniteAdeleRing ℚ) ℂ)
    (hpsiInf : ∀ x : InfiniteAdeleRing ℚ,
      psiInf x = NumberField.StandardAddChar.psiArch (algebraMap ℚ (InfiniteAdeleRing ℚ) a * x))
    [mA : MeasurableSpace (InfiniteAdeleRing ℚ)] [BorelSpace (InfiniteAdeleRing ℚ)]
    [mT : MeasurableSpace (InfiniteAdeleRing ℚ)ˣ] [BorelSpace (InfiniteAdeleRing ℚ)ˣ]
    (ν_add : MeasureTheory.Measure (InfiniteAdeleRing ℚ))
    (hν_add : ν_add = ENNReal.ofReal (|(a : ℝ)| ^ ((1 : ℝ) / 2)) •
      MeasureTheory.Measure.map (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).symm MeasureTheory.volume)
    (ν_mul : MeasureTheory.Measure (InfiniteAdeleRing ℚ)ˣ) [ν_mul.IsHaarMeasure]
    (ha : a ≠ 0)
    (w₀ : InfinitePlace K) (h₀ : w₀.IsReal)
    (P₂ : RealArchParam)
    (hP₂ : ((∃ (w₁ w₂ : InfinitePlace K) (h₁ : w₁.IsReal) (h₂ : w₂.IsReal),
          w₀ ≠ w₁ ∧ w₀ ≠ w₂ ∧ w₁ ≠ w₂ ∧ (∀ w : InfinitePlace K, w = w₀ ∨ w = w₁ ∨ w = w₂) ∧
          P₂ = RealArchParam.principal (uR w₁ h₁) (aR w₁ h₁) (uR w₂ h₂) (aR w₂ h₂)) ∨
        (∃ (wC : InfinitePlace K) (hC : wC.IsComplex), (∀ w : InfinitePlace K, w = wC ∨ w = w₀) ∧
          ((∃ hk : kC wC hC ≠ 0, P₂ = RealArchParam.discrete (uC wC hC) (kC wC hC).natAbs (Int.natAbs_pos.mpr hk)) ∨
           (kC wC hC = 0 ∧ P₂ = RealArchParam.principal (uC wC hC) 0 (uC wC hC) 1)))))
    (D : ArchDatumR P₂) (k₀ : ℤ)
    (hDW : ∀ (r : rowIsometrySubgroup₀ ℝ) (x : GL (Fin 2) ℝ),
        D.W ((x * (r : GL (Fin 2) ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          (archWeightCharℝ k₀ r : ℂ) * D.W (x : Matrix (Fin 2) (Fin 2) ℝ))
    (hDE : LanglandsTunnell.Converse.ArchCasimir.IsCasimirEigen D)
    (hDnz : ∃ g : GL (Fin 2) ℝ, D.W (g : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0)
    (hk₀min : (∀ (u₁ u₂ : ℂ) (a₁ a₂ : ZMod 2), P₂ = RealArchParam.principal u₁ a₁ u₂ a₂ →
        (k₀ = 0 ∨ k₀ = 1) ∧ ((k₀ : ZMod 2) = a₁ + a₂)) ∧
      (∀ (u : ℂ) (m : ℕ) (hm : 1 ≤ m), P₂ = RealArchParam.discrete u m hm → k₀ = (m : ℤ) + 1))
    (hk₀ : k₀ = 0)
    (δ : ℕ) (hδ : δ = 0 ∨ δ = 1)
    (hδpar : ∀ (u₁ u₂ : ℂ) (a₁ a₂ : ZMod 2), P₂ = RealArchParam.principal u₁ a₁ u₂ a₂ → ((δ : ℕ) : ZMod 2) = aR w₀ h₀ + a₁ + 1)
    (S : Matrix (Fin 2) (Fin 3) ℝ → ℂ)
    (hS : S = fun M => (((M 0 0 * M 1 1 - M 0 1 * M 1 0 : ℝ) : ℂ)) ^ δ *
        ((((M 0 0 : ℝ) : ℂ) + Complex.I * ((M 1 0 : ℝ) : ℂ)) ^ 2 + (((M 0 1 : ℝ) : ℂ) + Complex.I * ((M 1 1 : ℝ) : ℂ)) ^ 2) *
        ((((M 0 2 : ℝ) : ℂ) - Complex.I * ((M 1 2 : ℝ) : ℂ)) ^ 2) * gaussian3 M) :
    ∃ σ : (AdeleRing (𝓞 ℚ) ℚ)ˣ →* ℂˣ, IsAdmissibleTwist ℚ σ ∧
      ∃ s : ℂ, archZeta30 ν_mul (jacquetVector3 D (uR w₀ h₀) (aR w₀ h₀) (a : ℝ) psiInf S) (σ.comp E) s 1 ≠ 0 := by sorry
