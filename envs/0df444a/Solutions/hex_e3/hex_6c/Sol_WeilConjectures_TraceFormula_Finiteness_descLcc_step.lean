-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.descLcc_step
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:29:59.893518+00:00
-- url     : https://prove2.me/submissions/f7afc762-21c2-4498-8f60-8a26dfe76e2d

import Mathlib
import Definitions.hex_c1.hex_23.Def_WeilConjectures_HigherDirectImage_SpLccHeavy
import Definitions.hex_6a.hex_64.Def_WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy1
import Definitions.hex_0e.hex_a9.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy2
import Definitions.hex_ac.hex_94.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy4
import Theorems.hex_e6.hex_de.Thm_WeilConjectures_TraceFormula_Finiteness_awayLcc_shriek_pushforward_const
import Theorems.hex_9f.hex_83.Thm_WeilConjectures_TraceFormula_Finiteness_spBijective_of_lcc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.descLcc_step`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek WeilConjectures.HigherDirectImage.Sp

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  (n : ℕ)

attribute [instance] TrivData.finite TrivData.etale TrivData.integral TrivData.fin

variable [IsDomain A] [IsIntegrallyClosed A]

section LES

variable {Y X X' : Scheme.{0}}
  {Ω Ω' : Type}
  [Field Ω]
  [IsSepClosed Ω]
  [Field Ω']
  [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ X'}
  {t : Spec (.of Ω') ⟶ X'}
  (β : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
  (q : ℕ)

end LES

section Main

variable (hNF : NormalizationFiniteHyp) (hRS : RadicialSmoothHyp)
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]
  [IsFinite (i0 ≫ P1.π A)] [AlgebraicGeometry.Etale (i0 ≫ P1.π A)] (hn : IsUnit (n : A))

set_option maxHeartbeats 6400000 in
include hNF hRS K hn in

/-- Descending induction for generic constancy -/
theorem _root_.solution (m : ℕ) (h : DescLcc i0 n (m + 1)) : DescLcc i0 n m := by
  intro L hL hnL
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  by_cases hU : IsEmpty (openCompl i0).toScheme
  ·
    have hz : IsZero L := isZero_of_isZero_obj L fun W ↦ by
      have : IsEmpty W.left := ⟨fun x ↦ hU.false (W.hom x)⟩
      exact isZero_obj_of_isEmpty L W
    refine ⟨1, one_ne_zero, fun q _ ↦ isFiniteLocallyConstant_of_isZero ?_⟩
    exact (smallEtalePullback _).map_isZero ((higherDirectImage _ q).map_isZero
      ((shriek (jCompl i0)).map_isZero hz))
  rw [not_isEmpty_iff] at hU
  obtain ⟨T⟩ := nonempty_trivData i0 n L hL hnL
  let L₁ := kernel (trace T.p L)
  have hL₁ : IsFiniteLocallyConstant L₁ := lcc_kernel_trace T.p L hL
  have hnL₁ : n • 𝟙 L₁ = 0 := nsmul_kernel_trace T.p L hnL
  obtain ⟨T₁⟩ := nonempty_trivData i0 n L₁ hL₁ hnL₁
  let L₁₁ := kernel (trace T₁.p L₁)
  have hL₁₁ : IsFiniteLocallyConstant L₁₁ := lcc_kernel_trace T₁.p L₁ hL₁
  have hnL₁₁ : n • 𝟙 L₁₁ = 0 := nsmul_kernel_trace T₁.p L₁ hnL₁

  have hP : AwayLcc ((shriek (jCompl i0)).obj ((smallEtalePushforward T.p).obj ((restr T.p).obj L))) :=
    awayLcc_iso ((shriek (jCompl i0)).mapIso ((smallEtalePushforward T.p).mapIso T.e)).symm
      (awayLcc_shriek_pushforward_const hNF hRS K i0 T.p n hn T.M inferInstance T.kill)
  have hP₁ : AwayLcc ((shriek (jCompl i0)).obj
      ((smallEtalePushforward T₁.p).obj ((restr T₁.p).obj L₁))) :=
    awayLcc_iso ((shriek (jCompl i0)).mapIso ((smallEtalePushforward T₁.p).mapIso T₁.e)).symm
      (awayLcc_shriek_pushforward_const hNF hRS K i0 T₁.p n hn T₁.M inferInstance T₁.kill)
  obtain ⟨a₁, ha₁, h₁⟩ := h L hL hnL
  obtain ⟨a₂, ha₂, h₂⟩ := h L₁ hL₁ hnL₁
  obtain ⟨a₃, ha₃, h₃⟩ := h L₁₁ hL₁₁ hnL₁₁
  obtain ⟨a₄, ha₄, h₄⟩ := hP
  obtain ⟨a₅, ha₅, h₅⟩ := hP₁
  let a := a₁ * a₂ * a₃ * a₄ * a₅
  have ha : a ≠ 0 := by simp only [a]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero ha₁ ha₂) ha₃) ha₄) ha₅
  have d₁ : a₁ ∣ a := ⟨a₂ * a₃ * a₄ * a₅, by simp only [a]; ring⟩
  have d₂ : a₂ ∣ a := ⟨a₁ * a₃ * a₄ * a₅, by simp only [a]; ring⟩
  have d₃ : a₃ ∣ a := ⟨a₁ * a₂ * a₄ * a₅, by simp only [a]; ring⟩
  have d₄ : a₄ ∣ a := ⟨a₁ * a₂ * a₃ * a₅, by simp only [a]; ring⟩
  have d₅ : a₅ ∣ a := ⟨a₁ * a₂ * a₃ * a₄, by simp only [a]; ring⟩
  refine ⟨a, ha, fun q hq ↦ ?_⟩
  rcases hq.lt_or_eq with hq | rfl
  · exact lcc_away_dvd (h₁ q hq) d₁
  let F := smallEtalePullback (ιAway a)
  have : F.PreservesHomology := inferInstance
  have S1 := shortExact_shriek_trace i0 T.surj L
  have S2 := shortExact_shriek_trace i0 T₁.surj L₁
  have kP : ∀ m, IsFiniteLocallyConstant (F.obj ((higherDirectImage (P1.π A) m).obj
      ((shriek (jCompl i0)).obj ((smallEtalePushforward T.p).obj ((restr T.p).obj L))))) :=
    fun m ↦ lcc_away_dvd (h₄ m) d₄
  have kP₁ : ∀ m, IsFiniteLocallyConstant (F.obj ((higherDirectImage (P1.π A) m).obj
      ((shriek (jCompl i0)).obj ((smallEtalePushforward T₁.p).obj ((restr T₁.p).obj L₁))))) :=
    fun m ↦ lcc_away_dvd (h₅ m) d₅
  have k₂ : IsFiniteLocallyConstant (F.obj (RqS i0 (m + 1) L₁)) :=
    lcc_away_dvd (h₂ (m + 1) (le_refl _)) d₂
  have k₃ : IsFiniteLocallyConstant (F.obj (RqS i0 (m + 1) L₁₁)) :=
    lcc_away_dvd (h₃ (m + 1) (le_refl _)) d₃
  have hfin : FiniteStalks (F.obj (RqS i0 m L)) :=
    finiteStalks_LES (P1.π A) (ιAway a) S1 m (finiteStalks_of_lcc _ (kP m))
      (finiteStalks_of_lcc _ k₂)
  have hsp : SpBijective (F.obj (RqS i0 m L)) := by
    intro Ω Ω' _ _ _ _ s t β
    have B := fun (G : SmallEtaleAbelianSheaf (Spec (.of (Localization.Away a))))
      (hG : IsFiniteLocallyConstant G) ↦ spBijective_of_lcc G hG Ω Ω' s t β
    have sur₁ : Function.Surjective (sp β (F.obj (RqS i0 m L₁))) :=
      sp_surjective_LES (P1.π A) (ιAway a) S2 β m (B _ (kP₁ m)).2 (B _ k₃).2
        (B _ (kP₁ (m + 1))).1
    exact ⟨sp_injective_LES (P1.π A) (ιAway a) S1 β m sur₁ (B _ (kP m)).1 (B _ k₂).1,
      sp_surjective_LES (P1.π A) (ιAway a) S1 β m (B _ (kP m)).2 (B _ k₂).2
        (B _ (kP (m + 1))).1⟩
  exact isFiniteLocallyConstant_of_sp hfin hsp

end Main

end WeilConjectures.TraceFormula.Finiteness
end

end
