-- Prove2me | Theorems.hex_39.hex_32.Thm_WeilConjectures_Etale_pushforwardId_baseChange_const
-- name    : WeilConjectures.Etale.pushforwardId_baseChange_const
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:06:29.455223+00:00
-- url     : https://prove2.me/theorems/3932d13f-19dd-5743-a1e2-1eb8bc979246
-- title:
--   Base change for an identity map on constant sheaves
-- statement:
--   For $f=1_S$, $f'=1_{S'}$ in a cartesian square over $u=v:S'\to S$ and an abelian group $L$, the base change map followed by the composition isomorphisms, the transports along $f=1$ and $1_*\cong\mathrm{id}$ is the identification $v^*L_S\cong L_{S'}$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization $c_{1,g}=c_{f,1}=\mathrm{id}$), p. 111; Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 21.15.1 (tag 0736), p. 24 (base change map constructed on resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.pushforwardId_baseChange_const {S S' : Scheme.{0}} (f : S ⟶ S) (f' : S' ⟶ S')
    (hf : f = 𝟙 S) (hf' : f' = 𝟙 S') {u v : S' ⟶ S} (H : IsPullback u f' f v) (L : Ab.{1}) :
    (smallEtalePullback v).map
        ((eqToIso (congrArg (fun g => smallEtalePushforward g) hf)).hom.app (const S L) ≫
          (smallEtalePushforwardId S).hom.app (const S L)) ≫ (constIso v L).hom =
      (bcMap H).app (const S L) ≫ (smallEtalePushforward f').map (constIso u L).hom ≫
        (eqToIso (congrArg (fun g => smallEtalePushforward g) hf')).hom.app (const S' L) ≫
          (smallEtalePushforwardId S').hom.app (const S' L) := by sorry
