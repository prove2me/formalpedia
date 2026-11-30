-- Prove2me | Theorems.hex_1f.hex_b2.Thm_AutomorphicForm_levelTypeAverage_pseudoEisenstein_eq_pseudoEisenstein_levelTypeAverage_of_isSlabProfile
-- name    : AutomorphicForm.levelTypeAverage_pseudoEisenstein_eq_pseudoEisenstein_levelTypeAverage_of_isSlabProfile
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:28:56.725817+00:00
-- url     : https://prove2.me/theorems/1fb28abc-ed67-5617-b405-a4b0711be601
-- title:
--   Pseudo-Eisenstein series commute with right compact averages
-- statement:
--   Let $K$ be a number field, let $Z$ be a subgroup of the unit group of the adele ring of $K$ and let $\xi : Z \to \mathbb{C}^{\times}$ be a homomorphism all of whose values have absolute value $1$. Let $\kappa$ be a continuous complex function on the subgroup $\mathbf{K} =$ `adelicMaximalCompact K` of $GL_2(\mathbb{A}_K)$, consisting of those $k$ whose finite part lies in `finiteIntegralGL2` and each of whose archimedean components at a place $w$ is a row isometry (determinant of absolute value $1$ and preservation of $\|x\|^2+\|y\|^2$ by the row action), and let $P$ be an operator on complex functions on $GL_2(\mathbb{A}_K)$ satisfying $P\varphi(g)=\int_{\mathbf{K}}\kappa(k)\,\varphi(gk)\,dk$ for the Haar measure `maximalCompactHaar K` on $\mathbf{K}$. Let $\psi$ be a slab profile for $(Z,\xi)$: $\psi$ is measurable, invariant under left translation by the unipotent matrices $\begin{pmatrix}1&x\\0&1\end{pmatrix}$, $x \in \mathbb{A}_K$, and by the global points of the Borel subgroup (matrices over $K$ with vanishing lower-left entry), satisfies $\psi(zg)=\xi(z)\psi(g)$ for central scalars $z \in Z$, is bounded on each slab $d_1 \le \|\det g\| \le d_2$ with $d_1>0$, and vanishes outside a band $a \le \mathrm{adelicHeight}(g) \le b$ with $a>0$. Then for every $g \in GL_2(\mathbb{A}_K)$ the pseudo-Eisenstein series $\theta_\varphi(g) = \varphi(g) + \sum_{\beta \in K}' \varphi(w\,n(\beta)\,g)$, formed with the global Weyl element $w$, satisfies $\theta_{P\psi}(g) = (P\theta_\psi)(g)$.
--
--   This is the interchange of the pseudo-Eisenstein summation over the Bruhat cell with a right average against a continuous kernel on the maximal compact subgroup, valid because for a slab profile the summand has finite support uniformly over the compact. It is used in the Paley–Wiener and residual-projection statement for kernel averages over the determinant-one maximal compact.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_AutomorphicForm_levelTypeAverage_pseudoEisenstein_eq_pseudoEisenstein_levelTypeAverage_of_isSlabProfile.lean

import Definitions.hex_80.hex_86.Def_AutomorphicForm_TwistedOrbital
import Definitions.hex_c4.hex_7a.Def_NumberField_PrincipalLevel
import Definitions.hex_c8.hex_4b.Def_NumberField_TateGlobalZeta
import Definitions.hex_e3.hex_d4.Def_LanglandsTunnell_ConverseData
import Definitions.hex_f0.hex_21.Def_LocalLanglands_HeckeCosetLocal
import Definitions.hex_64.hex_86.Def_AutomorphicForm_AdelicKernel
import Definitions.hex_ce.hex_c7.Def_AutomorphicForm_CanonicalTruncationDomain
import Definitions.hex_cc.hex_07.Def_AutomorphicForm_GeometricRemainder
import Definitions.hex_9a.hex_7c.Def_AutomorphicForm_InducedSection
import Definitions.hex_47.hex_30.Def_AutomorphicForm_EtaFamily
import Definitions.hex_f8.hex_0c.Def_AutomorphicForm_WeylIntertwining
import Definitions.hex_28.hex_b8.Def_AutomorphicForm_SlabProfile
import Definitions.hex_37.hex_22.Def_AutomorphicForm_TruncationOperator
import Definitions.hex_df.hex_f4.Def_AutomorphicForm_CarrierPins
import Definitions.hex_8d.hex_88.Def_NumberField_AdelicHeight
import Definitions.hex_dc.hex_c0.Def_AutomorphicForm_AdelicMaximalCompact
import Definitions.hex_90.hex_14.Def_AutomorphicForm_ArchKFinite
import Definitions.hex_96.hex_d8.Def_AutomorphicForm_SmoothAutomorphicFnAt
import Definitions.hex_10.hex_bb.Def_NumberField_AdelicHaar
import Definitions.hex_16.hex_8b.Def_NumberField_AdelicBox
import Definitions.hex_ce.hex_74.Def_AutomorphicForm_RightConvolution
import Definitions.hex_84.hex_2a.Def_AutomorphicForm_AutomorphicFnAt
import Definitions.hex_14.hex_23.Def_AutomorphicForm_ResidualSpan
import Definitions.hex_e4.hex_f6.Def_NumberField_NormPowChar

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open MeasureTheory NumberField NumberField.AdelicLevel NumberField.AdelicBox NumberField.AdelicHaar
open AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open IsDedekindDomain
open scoped ComplexConjugate NNReal

attribute [local instance] NumberField.AdelicHaar.glBorel

theorem AutomorphicForm.levelTypeAverage_pseudoEisenstein_eq_pseudoEisenstein_levelTypeAverage_of_isSlabProfile
    (K : Type) [Field K] [NumberField K]
    (Z : Subgroup (AdeleRing (𝓞 K) K)ˣ) (ξ : Z →* ℂˣ) (hξu : ∀ z : Z, ‖((ξ z : ℂˣ) : ℂ)‖ = 1)
    (κ : ↥(adelicMaximalCompact K) → ℂ) (_hκ : Continuous κ)
    (P : (AdelicGL2 (𝓞 K) K → ℂ) → (AdelicGL2 (𝓞 K) K → ℂ))
    (_hP : ∀ (φ : AdelicGL2 (𝓞 K) K → ℂ) (g : AdelicGL2 (𝓞 K) K),
      P φ g = ∫ k, κ k * φ (g * (k : AdelicGL2 (𝓞 K) K)) ∂(maximalCompactHaar K))
    (ψ : AdelicGL2 (𝓞 K) K → ℂ) (_hψ : AutomorphicForm.IsSlabProfile K Z ξ ψ)
    (g : AdelicGL2 (𝓞 K) K) :
    AutomorphicForm.pseudoEisenstein K (P ψ) g = P (AutomorphicForm.pseudoEisenstein K ψ) g := by sorry
