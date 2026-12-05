-- Prove2me | solution 1 for WeilConjectures.Etale.levelSection_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:12:04.861053+00:00
-- url     : https://prove2.me/submissions/f5b81c23-57e1-4d4c-8d22-da054be6cc5c

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations
import Definitions.hex_e6.hex_23.Def_WeilConjectures_Etale_LevelSectionRestrictDefs
import Theorems.hex_7c.hex_44.Thm_WeilConjectures_Etale_comp_chain
import Theorems.hex_68.hex_1e.Thm_WeilConjectures_Etale_pullbackComp_inv_left_fst

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.levelSection_restrict`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.FormalCoverTrivializations

namespace WeilConjectures.Etale

variable {A : Type} [CommRing A]

/-- Level sections are compatible with restriction -/
theorem _root_.solution (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    (r : ℕ) {m n : ℕ} (h : m ≤ n) (e : Trivialization U E r n) (i : Fin r) :
    levelSection U E r m (restrictTrivialization U E r h e) i =
      levelTransition U h ≫ levelSection U E r n e i := by
  have h1 : (splitBaseChangeIso (levelTransition U h) r).inv.left ≫
      pullback.fst (splitProjection (level U n) r) (levelTransition U h) =
        splitMap (levelTransition U h) r :=
    (splitSquare (levelTransition U h) r).isoPullback_hom_fst
  have h2 : Sigma.ι (fun _ : Fin r ↦ level U m) i ≫ splitMap (levelTransition U h) r =
      levelTransition U h ≫ Sigma.ι (fun _ : Fin r ↦ level U n) i := by
    simp [splitMap]
  have h3 : ((smallEtaleBaseChange (levelTransition U h)).map e.inv).left ≫
      pullback.fst (pullback.snd E.hom (levelInclusion U n)) (levelTransition U h) =
        pullback.fst (splitProjection (level U n) r) (levelTransition U h) ≫ e.inv.left := by
    dsimp only [smallEtaleBaseChange, id]
    exact pullback.lift_fst _ _ _
  have h4 : (levelObjectComparison U E h).inv.left ≫ pullback.fst E.hom (levelInclusion U m) =
      pullback.fst (pullback.snd E.hom (levelInclusion U n)) (levelTransition U h) ≫
        pullback.fst E.hom (levelInclusion U n) := by
    exact pullbackComp_inv_left_fst _ _ _ _ E
  change Sigma.ι (fun _ : Fin r ↦ level U m) i ≫
      ((splitBaseChangeIso (levelTransition U h) r).inv.left ≫
        ((smallEtaleBaseChange (levelTransition U h)).map e.inv).left ≫
          (levelObjectComparison U E h).inv.left) ≫ pullback.fst E.hom (levelInclusion U m) =
    levelTransition U h ≫ Sigma.ι (fun _ : Fin r ↦ level U n) i ≫ e.inv.left ≫
      pullback.fst E.hom (levelInclusion U n)
  exact comp_chain _ _ _ _ _ _ _ _ _ _ _ _ h4 h3 h1 h2

end WeilConjectures.Etale
end

end
