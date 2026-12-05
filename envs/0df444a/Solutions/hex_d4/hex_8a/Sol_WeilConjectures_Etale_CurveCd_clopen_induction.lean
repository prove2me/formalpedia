-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.clopen_induction
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:43.578155+00:00
-- url     : https://prove2.me/submissions/e85e45d8-9979-47bf-be50-8699efb7dd2b

import Mathlib
import Theorems.hex_9e.hex_c7.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isClopen_isConnected
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CurveCd.clopen_induction`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale WeilConjectures.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

section Decomposition

/-- Induction over the clopen subsets of a noetherian scheme -/
theorem _root_.solution {X : Scheme.{0}} [IsNoetherian X] (P : X.Opens → Prop) (hempty : P ⊥)
    (hconn : ∀ W : X.Opens, IsClopen (W : Set X) → _root_.IsConnected (W : Set X) → P W)
    (hsplit : ∀ A B : X.Opens, IsClopen (A : Set X) → IsClopen (B : Set X) → Disjoint A B →
      P A → P B → P (A ⊔ B)) :
    ∀ W : X.Opens, IsClopen (W : Set X) → P W := by
  suffices h : ∀ C : TopologicalSpace.Closeds X, ∀ W : X.Opens, (W : Set X) = C →
      IsClopen (W : Set X) → P W from fun W hW ↦ h ⟨W, hW.isClosed⟩ W rfl hW
  intro C
  induction C using (wellFounded_lt (α := TopologicalSpace.Closeds X)).induction with
  | _ C ih =>
  intro W hWC hW
  by_cases hne : (W : Set X).Nonempty
  swap
  · have hW0 : W = ⊥ := by
      ext x
      simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hx ↦ hne ⟨x, hx⟩
    rw [hW0]
    exact hempty
  haveI : Nonempty ↥(W : Set X) := hne.to_subtype
  obtain ⟨Z, hZc, hZconn⟩ := TraceFormula.Finiteness.exists_isClopen_isConnected (α := ↥(W : Set X))
  let A : X.Opens := ⟨Subtype.val '' Z, hW.isOpen.isOpenMap_subtype_val _ hZc.isOpen⟩
  have hAc : IsClopen (A : Set X) :=
    ⟨hW.isClosed.isClosedMap_subtype_val _ hZc.isClosed, A.isOpen⟩
  have hAconn : _root_.IsConnected (A : Set X) := hZconn.image _ continuous_subtype_val.continuousOn
  have hAW : (A : Set X) ⊆ W := Set.image_subset_iff.mpr fun x _ ↦ x.2
  by_cases hAeq : (A : Set X) = W
  · have : A = W := TopologicalSpace.Opens.ext hAeq
    rw [← this]
    exact hconn A hAc hAconn
  let B : X.Opens := ⟨(W : Set X) \ A, hW.isOpen.sdiff hAc.isClosed⟩
  have hBc : IsClopen (B : Set X) := ⟨hW.isClosed.sdiff hAc.isOpen, B.isOpen⟩
  have hdisj : Disjoint A B := by
    rw [disjoint_iff]
    ext x
    simp only [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot, Set.mem_inter_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hxA hxB
    exact hxB.2 hxA
  have hAB : A ⊔ B = W := by
    ext x
    simp only [TopologicalSpace.Opens.coe_sup, Set.mem_union]
    constructor
    · rintro (h | h)
      · exact hAW h
      · exact h.1
    · intro hx
      by_cases hxA : x ∈ (A : Set X)
      · exact Or.inl hxA
      · exact Or.inr ⟨hx, hxA⟩
  have hlt : ∀ (D : X.Opens) (hD : IsClopen (D : Set X)), (D : Set X) ⊆ W → (D : Set X) ≠ W →
      (⟨D, hD.isClosed⟩ : TopologicalSpace.Closeds X) < C := by
    intro D hD hDW hDne
    have hle : (⟨D, hD.isClosed⟩ : TopologicalSpace.Closeds X) ≤ C := by
      intro x hx
      show x ∈ (C : Set X)
      rw [← hWC]
      exact hDW hx
    have hne' : (⟨D, hD.isClosed⟩ : TopologicalSpace.Closeds X) ≠ C := fun h ↦
      hDne (by rw [hWC, ← h]; rfl)
    exact lt_of_le_of_ne hle hne'
  have hBne : (B : Set X) ≠ W := fun h ↦ by
    obtain ⟨a, ha⟩ := hAconn.nonempty
    have : a ∈ (B : Set X) := h ▸ hAW ha
    exact this.2 ha
  have hPA := ih _ (hlt A hAc hAW hAeq) A rfl hAc
  have hPB := ih _ (hlt B hBc (fun x hx ↦ hx.1) hBne) B rfl hBc
  rw [← hAB]
  exact hsplit A B hAc hBc hdisj hPA hPB

end Decomposition

end WeilConjectures.Etale.CurveCd
end

end
