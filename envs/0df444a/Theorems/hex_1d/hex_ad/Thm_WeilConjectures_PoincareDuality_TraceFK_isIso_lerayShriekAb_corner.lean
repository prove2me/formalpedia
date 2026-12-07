-- Prove2me | Theorems.hex_1d.hex_ad.Thm_WeilConjectures_PoincareDuality_TraceFK_isIso_lerayShriekAb_corner
-- name    : WeilConjectures.PoincareDuality.TraceFK.isIso_lerayShriekAb_corner
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:36.175157+00:00
-- url     : https://prove2.me/theorems/1dad6855-1a27-5506-bdd4-71e6c449bb17
-- title:
--   The top corner of compactly supported pushforward
-- statement:
--   Here `lerayShriekAb j p` $=Rp_*\circ j_!$ is compactly supported pushforward along an open $j:X\to P$ followed by $p:P\to S$, and `constantLevelComplex ℓ X` the system of constant sheaves $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ in degree 0. For $E$ with $\ell$-primary cohomology concentrated in degrees $\le e$, for $p$ proper and locally projective over a perfect field, $S$ locally noetherian, fibres of $X$ over $S$ of dimension at most $d$ and $\ell$ invertible on $S$, the map $H^{e+2d}(Rp_*j_!E)\to R^{2d}p_!H^e(E)$ is an isomorphism.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, § 1, “Composition of Trace Mappings”, p. 137 (PDF p. 153): the vanishing theorem and the Leray spectral sequence give R^{2d(X/S)} f_! ≅ R^{2d(T/S)} h_! R^{2d(X/T)} g_!. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cd.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCorner

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale DerivedCategory ZeroObject
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

open private WeilConjectures.PoincareDuality.TraceFK.shriekD from Definitions.hex_cd.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCorner
open private shriekD from Definitions.hex_cd.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCorner

theorem WeilConjectures.PoincareDuality.TraceFK.isIso_lerayShriekAb_corner {K : Type} [Field K] [PerfectField K]
    {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] (hp : LocallyProjective K p)
    (d ℓ : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (E : DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : ∀ i : ℤ, ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ i).obj E) = 0)
    (e : ℤ) :
    IsIso ((DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (e + 2 * (d : ℤ))).map
      ((derivedPush p).map
        ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app ((shriekD j).obj E)))) := by sorry
