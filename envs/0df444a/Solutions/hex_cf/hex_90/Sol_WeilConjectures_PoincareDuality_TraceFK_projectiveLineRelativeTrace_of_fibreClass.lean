-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.projectiveLineRelativeTrace_of_fibreClass
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:14.783536+00:00
-- url     : https://prove2.me/submissions/f0d6bc08-137e-4f0e-99cd-3018e287125c

import Mathlib
import Definitions.hex_43.hex_47.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineFibreClassTraceHeavy
import Theorems.hex_86.hex_0e.Thm_WeilConjectures_PoincareDuality_TraceFK_bijective_projectiveLineKummerMap_stalk
import Theorems.hex_a2.hex_4c.Thm_WeilConjectures_PoincareDuality_TraceFK_projectiveLineKummer_fibre
import Theorems.hex_9b.hex_0d.Thm_WeilConjectures_PoincareDuality_TraceFK_projectiveLineRelativeTrace_kummer
import Theorems.hex_ef.hex_04.Thm_WeilConjectures_PoincareDuality_TraceFK_degree_of_class_germ

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.projectiveLineRelativeTrace_of_fibreClass`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.HigherDirectImage.Sp (constGerm bijective_constGerm tP)

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
private theorem projectiveLineFibreDegree_kummer {A Ω : Type} [CommRing A]
    [Field Ω] [IsAlgClosed Ω] (ρ : A →+* Ω) {v : P1 Ω ⟶ P1 A}
    (h : IsPullback v (P1.π Ω) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)))
    (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
    (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hm : IsUnit (m : Γ(P1 A, ⊤))) (hmΩ : (m : Ω) ≠ 0) :
    projectiveLineFibreDegree ρ v m hζ hu hmΩ
      (res v (constZN (P1 A) m) 2 (projectiveLineKummerClass A m hζ hu hm)) = -1 := by
  let G := constZN (P1 A) m
  let ζ' := isPrimitiveRoot_map m hζ hu ρ
  change H2muEquivZMod (P1.π Ω) m hmΩ
    (Sheaf.H.map ((constIso v (ZN.{0} m)).hom ≫ phi (P1.π Ω) m ζ') 2
      ((Ext.mk₀ (freeSheafTerminalIso _ (termIsTerminal (P1 Ω))).inv).comp
        (res v G 2 (projectiveLineKummerClass A m hζ hu hm)) (zero_add 2))) = -1
  rw [Sheaf.H.map_apply, Ext.comp_assoc_of_third_deg_zero]
  exact projectiveLineKummer_fibre h m hζ hu hm hmΩ

set_option backward.isDefEq.respectTransparency.types false in

/-- The relative trace of the projective line is the Kummer–Picard degree of a fibre class -/
theorem _root_.solution
    (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (ρ : A →+* Ω) {v : P1 Ω ⟶ P1 A}
    (h : IsPullback v (P1.π Ω) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)))
    (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
    (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hm : IsUnit (m : Γ(P1 A, ⊤))) (hmA : IsUnit (m : A)) (hmΩ : (m : Ω) ≠ 0) :
    let s := Spec.map (CommRingCat.ofHom ρ)
    let p := 𝟙 (Spec (.of Ω))
    let Φ := Scheme.pointSmallEtale p
    let Ψ := Scheme.pointSmallEtale (p ≫ s)
    let G := constZN (P1 A) m
    let G' := (smallEtalePullback v).obj G
    let R := (higherDirectImage (P1.π A) 2).obj G
    let R' := (higherDirectImage (P1.π Ω) 2).obj G'
    ∀ (z : ToType (Ψ.sheafFiber.obj R))
      (x : Ext (freeSheaf (smallEtaleSiteTopology (P1 Ω)) (topEtale (P1 Ω))) G' 2),
      Φ.sheafFiber.map (higherDirectImageBaseChange h 2 G)
        ((sheafFiberPullbackIso s p).hom.app R z) =
          Φ.toPresheafFiber (topEtale _) (tP p) R'.obj (higherGlobalSection (P1.π Ω) 2 x) →
      Ψ.sheafFiber.map (projectiveLineRelativeTrace K m hζ hu hm hmA) z =
        constGerm (p ≫ s) (ZN.{0} m) ⟨projectiveLineFibreDegree ρ v m hζ hu hmΩ x⟩ := by
  intro s p Φ Ψ G G' R R' z x hx
  let e := projectiveLineKummerMap A m hζ hu hm
  let a := constGerm (p ≫ s) (ZN.{0} m)
  let b := Ψ.sheafFiber.map e
  let t := Ψ.sheafFiber.map (projectiveLineRelativeTrace K m hζ hu hm hmA)
  let d := (sheafFiberPullbackIso s p).hom.app R ≫ Φ.sheafFiber.map (higherDirectImageBaseChange h 2 G)
  let q := Φ.toPresheafFiber (topEtale _) (tP p) R'.obj
  let r := q.hom.comp (higherGlobalSectionHom (P1.π Ω) 2 G')
  let deg := projectiveLineFibreDegree ρ v m hζ hu hmΩ
  let x₀ := projectiveLineKummerClass A m hζ hu hm
  have hs : p ≫ s = s := Category.id_comp s
  have hb : Function.Bijective b :=
    (congrArg (fun w ↦ Function.Bijective ((Scheme.pointSmallEtale w).sheafFiber.map e)) hs).mpr
      (bijective_projectiveLineKummerMap_stalk K ρ h m hζ hu hm hmA)
  have hi : IsIso q := isIso_germ_topEtale_id R'.obj
  have hr : Function.Injective r := (asIso q).addCommGroupIsoToAddEquiv.injective.comp
    (bijective_higherGlobalSection_sepClosed (P1.π Ω) 2 G').1
  have hc : d (b (a ⟨1⟩)) = r (res v G 2 x₀) := by
    rw [projectiveLineKummerMap_germ_one A (p ≫ s) m hζ hu hm]
    exact higherGlobalSection_germ_baseChange h p 2 x₀
  have hd : deg (res v G 2 x₀) = -1 :=
    projectiveLineFibreDegree_kummer ρ h m hζ hu hm hmΩ
  have ht : t (b (a ⟨1⟩)) = -a ⟨1⟩ := by
    have hτ := projectiveLineRelativeTrace_kummer K m hζ hu hm hmA (p ≫ s)
    rw [← projectiveLineKummerMap_germ_one A (p ≫ s) m hζ hu hm] at hτ
    exact hτ
  exact WeilConjectures.PoincareDuality.TraceFK.degree_of_class_germ m a.hom (b.hom.comp a.hom) d.hom r deg.toAddMonoidHom t.hom
    (hb.2.comp (bijective_constGerm (p ≫ s) (ZN.{0} m)).2) hr (res v G 2 x₀) hc hd ht z x hx

end WeilConjectures.PoincareDuality.TraceFK
end

end
