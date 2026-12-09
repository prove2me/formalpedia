-- Prove2me | Theorems.hex_14.hex_54.Thm_RamanujanPetersson_EtFinite_noThinSec_of_hcZero
-- name    : RamanujanPetersson.EtFinite.noThinSec_of_hcZero
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:59:12.993995+00:00
-- url     : https://prove2.me/theorems/145419d6-19f0-5d2d-92cc-ba608a733552
-- title:
--   On an open subscheme of $\mathbb{P}^1_k$, $H^0_c = 0$ excludes nonzero étale sections with nowhere dense support
-- statement:
--   Let $k$ be an algebraically closed field, $\Lambda$ a commutative ring, and $U$ a scheme with an open immersion $U \to \mathbb{P}^1_k$. Let $f\colon U \to B$ be a morphism to a scheme $B$ whose underlying space is Jacobson, with a compactification $U \xrightarrow{j'} Z \xrightarrow{i} P \xrightarrow{\bar f} B$ ($j'$ an open immersion, $i$ a closed immersion, $\bar f$ proper, $\bar f \circ i \circ j' = f$). Let $G$ be a sheaf of $\Lambda$-modules on the small étale site of $U$ with $H^0_c(U, G) = \operatorname{Hom}(\Lambda_P, i_* j'_! G) = 0$. Then $G$ has no nonzero section with nowhere dense support: for every étale $V \to U$ and every $s \in G(V)$, if the support of $s$ (the set of points $v \in V$ at which a germ of $s$ at a geometric point over $v$ is nonzero) has empty interior in $V$, then $s = 0$.
--
--   (For $U = \mathbb{A}^1_k$, $B = \operatorname{Spec} k$ and the compactification $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ this is the step \"no punctual sections\" used for curves: a section with nowhere dense support is supported on finitely many closed points, hence is compactly supported.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtFinite_004`, whose import closure is a library of étale sheaf theory on schemes built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `P1 k` = `Proj k[X_0, X_1]`; `Cpt f` = a compactification of `f : U ⟶ B`, i.e. a structure with schemes `P`, `Z`, an open immersion `j : U ⟶ Z`, a closed immersion `i : Z ⟶ P` and a proper `fbar : P ⟶ B` with `j ≫ i ≫ fbar = f`; `HcZero c G` = `Subsingleton (c.Hc Λ Set.univ G 0)`, where `c.Hc Λ Set.univ G 0` is `Abelian.Ext` of degree $0$ from the constant sheaf $\Lambda_P$ to $i_* j_! G$ (`j_!` = the left adjoint `lsh` of the restriction along the open immersion); `NoThinSec G` = `∀ (V : U.Etale) (w : G.obj.obj (op V)), interior (Cech.supp G w) = ∅ → w = 0`, where `Cech.supp G w` is the set of points `fpt y a` of `V.left` (`y : U`, `a` in the fibre of the geometric point `geomPtAt y` over `V`, i.e. `Spec (SeparableClosure κ(y)) ⟶ U` lifted to `V`) at which the germ of `w` is nonzero. The open immersion `j : U ⟶ P1 k` only records that `U` is an open subscheme of the projective line; `[JacobsonSpace B]` is the Jacobson hypothesis on `B`. The statement is not vacuous: for $U = \mathbb{A}^1_k$ (with `chartA1 k : A1 k ⟶ P1 k`, `B = Spec k`, `c = A1.cpt k`) the constant sheaf $\Lambda$ satisfies the hypothesis (a section of $j_!\Lambda$ on the connected $\mathbb{P}^1_k$ vanishes at $\infty$, hence everywhere), and the hypothesis is essential: for $\Lambda \neq 0$ and a closed point $x$ the skyscraper sheaf $x_*\Lambda$ has a nonzero global section supported on $\{x\}$, which is nowhere dense, and $H^0_c(\mathbb{A}^1_k, x_*\Lambda) = \Lambda \neq 0$.
-- source:
--   SGA 4, Exposé XVII (cohomology with compact support); lemma R27 item (2) (PUNCT-CURVE) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_22.hex_c5.Def_RPLib_FX_EtFinite_004

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtFinite

theorem RamanujanPetersson.EtFinite.noThinSec_of_hcZero
    {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {U : Scheme.{0}}
    (j : U ⟶ P1 k) [IsOpenImmersion j] {B : Scheme.{0}} {f : U ⟶ B} [JacobsonSpace B]
    (c : Cpt f) (G : EtSh Λ U) (h : HcZero c G) :
    NoThinSec G := by
  sorry
