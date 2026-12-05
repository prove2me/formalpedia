-- Prove2me | Theorems.hex_2b.hex_fd.Thm_WeilConjectures_CurveTrace_Nonreduced_normalized_multidegree_bijective_of_finite_closed
-- name    : WeilConjectures.CurveTrace.Nonreduced.normalized_multidegree_bijective_of_finite_closed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:31:03.297638+00:00
-- url     : https://prove2.me/theorems/2bfd1a60-d093-5017-9e09-057c0d87bee5
-- title:
--   The multidegree is bijective when the comparison is an isomorphism off a finite closed subset
-- statement:
--   Let $k$ be algebraically closed, $N$ normalized components for $(j,p)$ (finitely many components), $i:T\to P_{\mathrm{red}}$ a closed immersion with $T$ finite over $k$, and $n\ge1$ invertible. If $(\beta_a)_a:\mu_{P_{\mathrm{red}},n}\to\bigoplus_aN_{a*}\mu_n$ is a monomorphism and an isomorphism on the complement of $T$, then the multidegree $H^2(P_{\mathrm{red}},\mu_n)\to(\mathbb Z/n)^{\text{components}}$ (`componentDegree` for each component) is bijective.
--   `NormalizedComponents j p` is a choice, for each irreducible component $i$ of $X$, of an integral curve $N_i$ with a finite map $N_i\to P_{\mathrm{red}}$ (its normalization); `betaMu (N.map i) n` is the comparison $\mu_{P_{\mathrm{red}},n}\to(N_i\to P_{\mathrm{red}})_*\mu_{N_i,n}$ and `componentDegree` the resulting degree $H^2(P_{\mathrm{red}},\mu_n)\to H^2(N_i,\mu_n)\cong\mathbb Z/n$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. IX, Corollary 4.7, p. 24; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.2, p. 306; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.46.4 (tag 04CA), p. 69; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.55.2 (tag 03QP), p. 83; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.92.2 (tag 095U), p. 187. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9e.hex_c0.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy
import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Mathlib

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.normalized_multidegree_bijective_of_finite_closed
    {k : Type} [Field k] [IsAlgClosed k] {X P T : Scheme.{0}}
    {j : X ⟶ P} {p : P ⟶ Spec (.of k)}
    (N : NormalizedComponents j p) [Fintype (irreducibleComponents X)]
    (i : T ⟶ reduction P) [IsClosedImmersion i] [IsFinite (i ≫ (reductionInclusion P ≫ p))]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    [hmono : Mono (biproduct.lift (fun a => betaMu (N.map a) n))]
    (h : IsIso ((restr (jCompl i)).map (biproduct.lift (fun a => betaMu (N.map a) n)))) :
    Function.Bijective (AddMonoidHom.pi (fun a => componentDegree N n hn a)) := by sorry
