-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.hc_vanishing_field_curve_ell_prime
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:56:40.055459+00:00
-- url     : https://prove2.me/submissions/2598366d-b9f6-4492-8fbb-28458ccddf8f

import Mathlib
import Definitions.hex_82.hex_ec.Def_WeilConjectures_Etale_RfShriekAbsoluteHeavy
import Theorems.hex_60.hex_20.Thm_WeilConjectures_Etale_CurveCd_isFinite_fromNormalization
import Theorems.hex_cb.hex_81.Thm_WeilConjectures_Etale_CurveCd_isFinite_of_proper_dimZero
import Theorems.hex_53.hex_c8.Thm_WeilConjectures_Etale_CurveCd_isIso_pullback_snd_nu
import Theorems.hex_f8.hex_fb.Thm_WeilConjectures_Etale_CurveCd_isReduced_vanishingIdeal_subscheme
import Theorems.hex_e9.hex_4a.Thm_WeilConjectures_Etale_CurveCd_smooth_nu
import Theorems.hex_b6.hex_14.Thm_WeilConjectures_Etale_CurveCd_subsingleton_H_of_proper_smooth_dimLeOne
import Theorems.hex_76.hex_35.Thm_WeilConjectures_Etale_CurveCd_subsingleton_H_shriek_of_closed_prime
import Theorems.hex_7c.hex_5b.Thm_WeilConjectures_Etale_CurveCd_topologicalKrullDim_le_zero_of_range
import Theorems.hex_7d.hex_76.Thm_WeilConjectures_Etale_CurveCd_topologicalKrullDim_nu_le
import Theorems.hex_a7.hex_86.Thm_WeilConjectures_Etale_RfShriek_isConstructibleTorsion_shriek_of_isConstructible
import Theorems.hex_fd.hex_a5.Thm_WeilConjectures_Etale_RfShriek_topologicalKrullDim_closure_le

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CurveCd.hc_vanishing_field_curve_ell_prime`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale WeilConjectures.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

theorem subsingleton_H_of_proper_dimZero {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]
    (hdim : topologicalKrullDim Z ≤ 0) (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0) (G : SmallEtaleAbelianSheaf Z)
    (hG : IsConstructibleTorsion G) (hℓG : ℓ • 𝟙 G = 0) (r : ℕ) (hr : 0 < r) :
    Subsingleton (G.H r) := by
  haveI := isFinite_of_proper_dimZero c hdim
  let a : Z ⟶ Proj.PS K 0 := c ≫ inv (ProjSpace.π K 0)
  haveI : IsFinite a := inferInstance
  exact RfShriek.subsingleton_H_of_finite_PS a (n := 0) (by exact_mod_cast hdim) ℓ hℓ G hG hℓG r
    (by omega)

section Excision

variable {Z : Scheme.{0}}

open CategoryTheory.Abelian in

lemma subsingleton_H_left {S : ShortComplex (SmallEtaleAbelianSheaf Z)} (hS : S.ShortExact)
    (n : ℕ) [Subsingleton (S.X₃.H n)] [Subsingleton (S.X₂.H (n + 1))] :
    Subsingleton (S.X₁.H (n + 1)) := by
  refine ⟨fun x y ↦ ?_⟩
  have h : ∀ z : S.X₁.H (n + 1), z = 0 := fun z ↦ by
    obtain ⟨z₃, hz₃⟩ := Ext.covariant_sequence_exact₁ _ hS z (Subsingleton.elim _ _) rfl
    rw [← hz₃, Subsingleton.elim z₃ 0, Ext.zero_comp]
  rw [h x, h y]

theorem subsingleton_H_excision_X₃ {Y : Scheme.{0}} (i : Y ⟶ Z) [IsClosedImmersion i]
    (cY : Y ⟶ Spec (.of K)) [IsProper cY] (hY : topologicalKrullDim Y ≤ 0) (ℓ : ℕ)
    (hℓ : (ℓ : K) ≠ 0) (F : SmallEtaleAbelianSheaf Z) (hF : IsConstructibleTorsion F)
    (hℓF : ℓ • 𝟙 F = 0) (n : ℕ) (hn : 0 < n) :
    Subsingleton ((excisionComplex i F).X₃.H n) := by
  have := subsingleton_H_of_proper_dimZero cY hY ℓ hℓ ((smallEtalePullback i).obj F)
    (isConstructibleTorsion_pullback i hF) (TorsionKilling.nsmul_id_map _ hℓF) n hn
  exact (HClosedEquiv i ((smallEtalePullback i).obj F) n).toEquiv.subsingleton

theorem subsingleton_H_of_excision {Y : Scheme.{0}} (i : Y ⟶ Z) [IsClosedImmersion i]
    (cY : Y ⟶ Spec (.of K)) [IsProper cY] (hY : topologicalKrullDim Y ≤ 0) (ℓ : ℕ)
    (hℓ : (ℓ : K) ≠ 0) (F : SmallEtaleAbelianSheaf Z) (hF : IsConstructibleTorsion F)
    (hℓF : ℓ • 𝟙 F = 0) (n : ℕ) (hn : 0 < n)
    (h₁ : Subsingleton ((excisionComplex i F).X₁.H n)) : Subsingleton (F.H n) :=
  @TraceFormula.Finiteness.subsingleton_H_middle _ _ (excision_shortExact i F) n h₁
    (subsingleton_H_excision_X₃ i cY hY ℓ hℓ F hF hℓF n hn)

theorem subsingleton_H_excision_X₁ {Y : Scheme.{0}} (i : Y ⟶ Z) [IsClosedImmersion i]
    (cY : Y ⟶ Spec (.of K)) [IsProper cY] (hY : topologicalKrullDim Y ≤ 0) (ℓ : ℕ)
    (hℓ : (ℓ : K) ≠ 0) (F : SmallEtaleAbelianSheaf Z) (hF : IsConstructibleTorsion F)
    (hℓF : ℓ • 𝟙 F = 0) (n : ℕ) (hn : 0 < n) (h₂ : Subsingleton (F.H (n + 1))) :
    Subsingleton ((excisionComplex i F).X₁.H (n + 1)) :=
  @subsingleton_H_left _ _ (excision_shortExact i F) n
    (subsingleton_H_excision_X₃ i cY hY ℓ hℓ F hF hℓF n hn) h₂

end Excision

section Skeleton

theorem exists_reduced_closure_subscheme {K' : Type} [Field K'] {U P : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] (g : P ⟶ Spec (.of K')) [LocallyOfFiniteType g] :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ P) (_ : IsClosedImmersion ι) (_ : IsReduced Z),
      Set.range j.base ⊆ Set.range ι.base ∧ topologicalKrullDim Z ≤ topologicalKrullDim U := by
  let C : TopologicalSpace.Closeds P := ⟨closure (Set.range j.base), isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  have hr : Set.range I.subschemeι.base = closure (Set.range j.base) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  refine ⟨I.subscheme, I.subschemeι, inferInstance, isReduced_vanishingIdeal_subscheme C,
    hr ▸ subset_closure, ?_⟩
  have e := (I.subschemeι.isClosedEmbedding.isEmbedding).toHomeomorph
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph]
  have h := RfShriek.topologicalKrullDim_closure_le j g
  rw [← hr] at h
  exact h

variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]

theorem exists_closed_compl_smoothLocus [IsReduced Z] (hdim : topologicalKrullDim Z ≤ 1) :
    ∃ (Y : Scheme.{0}) (i : Y ⟶ Z) (_ : IsClosedImmersion i),
      Set.range i.base = (c.smoothLocus : Set Z)ᶜ ∧ topologicalKrullDim Y ≤ 0 := by
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian c
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace c
  haveI : IsNoetherian Z := {}
  let C : TopologicalSpace.Closeds Z :=
    ⟨(c.smoothLocus : Set Z)ᶜ, c.smoothLocus.isOpen.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  have hr : Set.range I.subschemeι.base = (c.smoothLocus : Set Z)ᶜ := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  exact ⟨I.subscheme, I.subschemeι, inferInstance, hr,
    topologicalKrullDim_le_zero_of_range I.subschemeι hdim c.smoothLocus.isOpen
      (c.dense_smoothLocus_of_perfectField) hr⟩

theorem restr_iso_nu {Y : Scheme.{0}} (i : Y ⟶ Z) [IsClosedImmersion i]
    (hi : Set.range i.base = (c.smoothLocus : Set Z)ᶜ) (G : SmallEtaleAbelianSheaf Z) :
    Nonempty ((restr (jCompl i)).obj G ≅ (restr (jCompl i)).obj
      ((smallEtalePushforward (nu c)).obj ((smallEtalePullback (nu c)).obj G))) := by
  let j := jCompl i
  have hj : Set.range j.base ⊆ (c.smoothLocus : Set Z) := by
    rintro _ ⟨w, rfl⟩
    have hw : j.base w ∈ (Set.range i.base)ᶜ := w.2
    rw [hi, compl_compl] at hw
    exact hw
  let a := pullback.fst j (nu c)
  let b := pullback.snd j (nu c)
  haveI : IsIso a := by
    have := isIso_pullback_snd_nu c j hj
    rw [show a = (pullbackSymmetry j (nu c)).hom ≫ pullback.snd (nu c) j from
      (pullbackSymmetry_hom_comp_snd _ _).symm]
    infer_instance
  let F := (smallEtalePullback (nu c)).obj G
  have e1 : (restr b).obj F ≅ (smallEtalePullback a).obj ((restr j).obj G) :=
    (restrIsoPullback b).app F ≪≫ ((smallEtalePullbackComp b (nu c)).app G).symm ≪≫
      eqToIso (by rw [← pullback.condition]) ≪≫ (smallEtalePullbackComp a j).app G ≪≫
      (smallEtalePullback a).mapIso ((restrIsoPullback j).app G).symm
  have e2 : (restr j).obj G ≅ (smallEtalePushforward a).obj ((smallEtalePullback a).obj
      ((restr j).obj G)) :=
    ((smallEtalePushforward a).mapIso ((pullbackIsoPushforward a).app _) ≪≫
      (pushInvComp a).app _).symm
  exact ⟨e2 ≪≫ (smallEtalePushforward a).mapIso e1.symm ≪≫
    ((restrPushforwardIso j (nu c)).app F).symm⟩

include c in

theorem subsingleton_H_of_proper_reduced_curve [IsReduced Z] (hdim : topologicalKrullDim Z ≤ 1)
    (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0) (G : SmallEtaleAbelianSheaf Z) (hG : IsConstructibleTorsion G)
    (hℓG : ℓ • 𝟙 G = 0) (r : ℕ) (hr : 2 < r) : Subsingleton (G.H r) := by
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian c
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace c
  haveI : IsNoetherian Z := {}
  obtain ⟨Y, i, hi, hrange, hY⟩ := exists_closed_compl_smoothLocus c hdim
  haveI := hi
  haveI : IsFinite (nu c) := isFinite_fromNormalization K c c.smoothLocus.ι
  haveI : Smooth (nu c ≫ c) := smooth_nu c hdim
  let ν := nu c
  let νG := (smallEtalePullback ν).obj G
  let H := (smallEtalePushforward ν).obj νG
  have hνG : IsConstructibleTorsion νG := isConstructibleTorsion_pullback ν hG
  have hℓνG : ℓ • 𝟙 νG = 0 := TorsionKilling.nsmul_id_map _ hℓG
  have hH : IsConstructibleTorsion H :=
    TraceFormula.Finiteness.isConstructibleTorsion_pushforward_finite TraceFormula.Finiteness.radicialPushforwardHyp
      TraceFormula.Finiteness.genericSepFactorHyp ν hνG
  have hℓH : ℓ • 𝟙 H = 0 := TorsionKilling.nsmul_id_map _ hℓνG

  have hHm : ∀ m, 2 < m → Subsingleton (H.H m) := fun m hm ↦ by
    have := subsingleton_H_of_proper_smooth_dimLeOne (ν ≫ c)
      ((topologicalKrullDim_nu_le c).trans hdim) ℓ hℓ νG hνG hℓνG m hm
    exact (HFiniteEquiv ν νG m).toEquiv.subsingleton

  refine subsingleton_H_of_excision i (i ≫ c) hY ℓ hℓ G hG hℓG r (by omega) ?_
  obtain ⟨e₀⟩ := restr_iso_nu c i hrange G
  let e : (excisionComplex i G).X₁ ≅ (excisionComplex i H).X₁ := (shriek (jCompl i)).mapIso e₀
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  haveI := subsingleton_H_excision_X₁ i (i ≫ c) hY ℓ hℓ H hH hℓH q (by omega) (hHm (q + 1) hr)
  exact TraceFormula.Finiteness.subsingleton_H_of_iso e (q + 1)

end Skeleton

section Absolute

variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [IsProper g]

include g in

/-- Vanishing of the cohomology of an extension by zero above twice the dimension, in dimension at most one -/
theorem _root_.solution (d : ℕ) (hd1 : d ≤ 1) (hd : topologicalKrullDim U ≤ d)
    (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0) (F : SmallEtaleAbelianSheaf U) (hF : IsConstructibleTorsion F)
    (hℓF : ℓ • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace g
  haveI : IsNoetherian P := {}
  obtain ⟨Z, ι, hι, hred, hsub, hdimZ⟩ := exists_reduced_closure_subscheme j g
  haveI := hι
  haveI := hred
  have hdZ : topologicalKrullDim Z ≤ d := hdimZ.trans hd
  refine WeilConjectures.Etale.CurveCd.subsingleton_H_shriek_of_closed_prime j ι hsub ℓ F
    (RfShriek.isConstructibleTorsion_shriek_of_isConstructible j hF) hℓF r fun G hG hℓG ↦ ?_
  rcases Nat.lt_or_ge d 1 with h0 | h1
  · have hd0 : d = 0 := by omega
    subst hd0
    exact subsingleton_H_of_proper_dimZero (ι ≫ g) (by exact_mod_cast hdZ) ℓ hℓ G hG hℓG r
      (by omega)
  · exact subsingleton_H_of_proper_reduced_curve (ι ≫ g) (hdZ.trans (by exact_mod_cast hd1)) ℓ hℓ
      G hG hℓG r (by omega)

end Absolute

end WeilConjectures.Etale.CurveCd
end

end
