-- Prove2me | Theorems.hex_42.hex_46.Thm_WeilConjectures_Etale_chart_contribution_transfer
-- name    : WeilConjectures.Etale.chart_contribution_transfer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T22:51:57.751583+00:00
-- url     : https://prove2.me/theorems/4246530f-5266-5486-9268-b868a0645a4d
-- title:
--   Transfer and restriction of a chart contribution
-- statement:
--   For $f:X\to X$ finite flat of finite presentation and an open chart $\iota':W'\to X$ over $\iota:W\to X$, the contribution of $W'$ followed by the transfer of $f$ equals the inverse of $H^{2d}(X,f_*-)\cong H^{2d}(X,-)$, then the trace with supports of $(\iota',f)$ read on $\iota_!\Lambda_\nu$, then the counit of $\iota$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Global (Var 3) for the generator traces”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b)–c), pp. 359–360 (condition (Var 3), $e=0$); Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.11, p. 143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_cf.hex_af.Def_WeilConjectures_Etale_O4e8shEqHeavy1
import Definitions.hex_6d.hex_cb.Def_WeilConjectures_Etale_O4e8shEqHeavy2
import Definitions.hex_e4.hex_d4.Def_WeilConjectures_Etale_TraceFlatClopenRankHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_48.hex_e8.Def_WeilConjectures_Etale_TraceFlatSiteRankHeavy
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.CurveTrace.Nonreduced (chartCoeff)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.chart_contribution_transfer (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}} (d : ℕ)
    (f : X ⟶ X) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] (ν : ℕ)
    {W W' : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (ι' : W' ⟶ X) [IsOpenImmersion ι']
    (b : W' ⟶ W) [IsFinite b] [Flat b] [LocallyOfFinitePresentation b]
    (hsq : (𝟙 W' ≫ ι') ≫ f = (𝟙 W' ≫ b) ≫ ι) {Z : AddCommGrpCat.{1}}
    (h : (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj (const X (Lam.{0} ℓ ν)) ⟶ Z) :
    (compactH (𝟙 X) (2 * d)).map (genTransition (𝟙 X) ι' (Lam.{0} ℓ ν)) ≫
        (properLevelIso X (2 * d)).hom.app (const X (Lam.{0} ℓ ν)) ≫ o4e8φ ℓ X f d ν ≫ h =
      o4e8ψ ℓ ι' d ν ≫ o4e8HF f ((shriek (𝟙 W' ≫ ι')).obj (const W' (Lam.{0} ℓ ν))) d ≫
        (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
          ((smallEtalePushforward f).map ((shriek (𝟙 W' ≫ ι')).map
              (chartCoeff (𝟙 W' ≫ b) ι (𝟙 W' ≫ ι') f hsq (Lam.{0} ℓ ν))) ≫
            (supportedTrace (𝟙 W' ≫ ι') f).app ((shriek ι).obj (const W (Lam.{0} ℓ ν))) ≫
            etaleAug ι (Lam.{0} ℓ ν)) ≫ h := by sorry
