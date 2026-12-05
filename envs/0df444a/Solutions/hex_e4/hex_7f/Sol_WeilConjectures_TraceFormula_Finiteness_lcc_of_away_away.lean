-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.lcc_of_away_away
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:52.865458+00:00
-- url     : https://prove2.me/submissions/7a5a9c41-96fd-49af-a68e-a4a37f5367dd

import Mathlib
import Definitions.hex_d4.hex_ff.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.lcc_of_away_away`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

/-- Iterated localization -/
theorem _root_.solution {A : Type} [CommRing A] [IsDomain A] {a0 : A} (ha0 : a0 ≠ 0)
    (b : Localization.Away a0) (hb : b ≠ 0) :
    ∃ c : A, c ≠ 0 ∧ ∀ F : SmallEtaleAbelianSheaf (Spec (.of A)),
      IsFiniteLocallyConstant ((smallEtalePullback (ιAway b)).obj
        ((smallEtalePullback (ιAway a0)).obj F)) →
      IsFiniteLocallyConstant ((smallEtalePullback (ιAway c)).obj F) := by
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a0) b
  have hx : x ≠ 0 := by
    rintro rfl
    exact hb (IsLocalization.mk'_zero _)
  refine ⟨a0 * x, mul_ne_zero ha0 hx, fun F hF ↦ ?_⟩
  let C := Localization.Away (a0 * x)
  have hu0 : IsUnit (algebraMap A C a0) :=
    isUnit_of_mul_isUnit_left (x := _) (y := algebraMap A C x)
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit _)
  have hux : IsUnit (algebraMap A C x) :=
    isUnit_of_mul_isUnit_right (x := algebraMap A C a0)
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit _)
  let φ : Localization.Away a0 →+* C := IsLocalization.Away.lift a0 hu0
  have hφ : φ.comp (algebraMap A _) = algebraMap A C := IsLocalization.Away.lift_comp _ _
  have hub : IsUnit (φ (IsLocalization.mk' (Localization.Away a0) x s)) := by
    have hs : IsUnit (φ (algebraMap A _ (s : A))) := by
      obtain ⟨k, hk⟩ := s.2
      rw [← hk, map_pow, map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit a0 |>.map φ).pow k
    have hspec := IsLocalization.mk'_spec (Localization.Away a0) x s
    have h2 : φ (IsLocalization.mk' (Localization.Away a0) x s) * φ (algebraMap A _ (s : A)) =
        algebraMap A C x := by
      rw [← map_mul, hspec, ← RingHom.comp_apply, hφ]
    exact isUnit_of_mul_isUnit_left (h2 ▸ hux)
  let ψ : Localization.Away (IsLocalization.mk' (Localization.Away a0) x s) →+* C :=
    IsLocalization.Away.lift (IsLocalization.mk' (Localization.Away a0) x s) hub
  have hψ : ψ.comp (algebraMap (Localization.Away a0) _) = φ := IsLocalization.Away.lift_comp _ _
  have hc : ιAway (a0 * x) = Spec.map (CommRingCat.ofHom ψ) ≫
      ιAway (IsLocalization.mk' (Localization.Away a0) x s) ≫ ιAway a0 := by
    rw [ιAway, ιAway, ιAway, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc, hψ, hφ]
  refine (isFiniteLocallyConstant_iso ((pullbackEqIso hc).app F ≪≫
    (smallEtalePullbackComp _ _).app F ≪≫
      (smallEtalePullback _).mapIso ((smallEtalePullbackComp _ _).app F))).mpr ?_
  exact isFiniteLocallyConstant_pullback _ hF

end WeilConjectures.TraceFormula.Finiteness
end

end
