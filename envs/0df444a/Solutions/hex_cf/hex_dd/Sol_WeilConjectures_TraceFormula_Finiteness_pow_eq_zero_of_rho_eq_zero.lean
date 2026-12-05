-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.pow_eq_zero_of_rho_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:17:08.592553+00:00
-- url     : https://prove2.me/submissions/169cf430-1728-42b8-b895-c04ea740c820

import Mathlib
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
import Theorems.hex_96.hex_67.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isFrobPow
import Theorems.hex_6d.hex_d3.Thm_WeilConjectures_TraceFormula_Finiteness_frob_appTop_spec
import Theorems.hex_8c.hex_e9.Thm_WeilConjectures_TraceFormula_Finiteness_isIso_relFrob

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.pow_eq_zero_of_rho_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]

section Sandwich

variable {N : ℕ} {X X' : Scheme.{0}} (g : X' ⟶ X) (fX : X ⟶ Spec (.of (ZMod p))) (k : X ⟶ X')
  {FX : X ⟶ X} {FX' : X' ⟶ X'} (hFX : IsFrobPow p N fX FX) (hFX' : IsFrobPow p N (g ≫ fX) FX')
  (hk : k ≫ g = FX) (hk' : g ≫ k = FX')
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

include hFX hFX' hk hk' in

/-- The kernel of the strict henselization map is nil -/
theorem _root_.solution (x : OSh (s' ≫ g)) (hx : rho g s' x = 0) :
    x ^ p ^ N = 0 := by
  obtain ⟨A, e, he, ψ, h, a, rfl⟩ := exists_ιR (s' ≫ g) x
  have : Nontrivial A := ψ.hom.domain_nontrivial
  let V0 := specNbhd (s' ≫ g) A e ψ h

  have hx' : colimit.ι (shDiagram s') (op ((bcN g s').obj V0))
      ((bcFst g s' V0).appTop ((Scheme.ΓSpecIso A).inv a)) =
        colimit.ι (shDiagram s') (op ((bcN g s').obj V0)) 0 := by
    have e2 := ConcreteCategory.congr_hom (ι_rho g s' V0) ((Scheme.ΓSpecIso A).inv a)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e2
    rw [map_zero]
    exact e2.symm.trans hx
  obtain ⟨K, f1, f2, hK⟩ := (Concrete.colimit_rep_eq_iff_exists _ _ _).1 hx'
  rw [map_zero] at hK
  let W : Nbhd s' := K.unop
  let f : W ⟶ (bcN g s').obj V0 := f1.unop
  have hf0 : f.1.left.appTop ((bcFst g s' V0).appTop ((Scheme.ΓSpecIso A).inv a)) = 0 := hK
  let eW := W.1.hom
  have heW : Etale eW := W.1.prop
  let w := W.2.left
  have hw : w ≫ eW = s' := Over.w W.2
  obtain ⟨FW, hFW⟩ := exists_isFrobPow p N (eW ≫ g ≫ fX)
  obtain ⟨FV, hFV⟩ := exists_isFrobPow p N (e ≫ fX)
  obtain ⟨FB, hFB⟩ := exists_isFrobPow p N (pullback.snd e g ≫ g ≫ fX)
  have hRV := isIso_relFrob e hFV hFX
  set RV := (pullback.lift FV e (frob_naturality e rfl hFV hFX) : Spec A ⟶ pullback e FX)
  have hRfst : RV ≫ pullback.fst e FX = FV := pullback.lift_fst _ _ _
  have hRsnd : RV ≫ pullback.snd e FX = e := pullback.lift_snd _ _ _

  have hv : (w ≫ FW) ≫ eW = (s' ≫ g) ≫ k := by
    rw [Category.assoc, frob_naturality eW rfl hFW hFX', ← Category.assoc, hw, Category.assoc,
      hk']
  have hsk : Etale (pullback.snd eW k) := MorphismProperty.pullback_snd _ _ heW
  let V2 : Nbhd (s' ≫ g) := ⟨MorphismProperty.Over.mk ⊤ (pullback.snd eW k) hsk,
    Over.homMk (pullback.lift (w ≫ FW) (s' ≫ g) hv) (pullback.lift_snd _ _ _)⟩
  have hfW : f.1.left ≫ pullback.snd e g = eW := MorphismProperty.Over.w f.1
  let μ : pullback eW k ⟶ Spec A := pullback.fst eW k ≫ f.1.left ≫ pullback.fst e g
  have hμ : μ ≫ e = pullback.snd eW k ≫ FX := by
    change (pullback.fst eW k ≫ f.1.left ≫ pullback.fst e g) ≫ e = _
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc f.1.left, hfW,
      ← Category.assoc, pullback.condition, Category.assoc, hk]
  let ν : pullback eW k ⟶ Spec A := pullback.lift μ (pullback.snd eW k) hμ ≫ inv RV
  have hνe : ν ≫ e = pullback.snd eW k := by
    have hi : inv RV ≫ e = pullback.snd e FX := by rw [IsIso.inv_comp_eq, hRsnd]
    change (_ ≫ inv RV) ≫ e = _
    rw [Category.assoc, hi, pullback.lift_snd]
  have hνF : ν ≫ FV = μ := by
    have hi : inv RV ≫ FV = pullback.fst e FX := by rw [IsIso.inv_comp_eq, hRfst]
    change (_ ≫ inv RV) ≫ FV = _
    rw [Category.assoc, hi, pullback.lift_fst]

  have hwf : w ≫ f.1.left = pullback.lift (Spec.map ψ) s' h := by
    have := congrArg (fun t ↦ t.left) f.2
    exact this
  have nW : FW ≫ f.1.left = f.1.left ≫ FB := frob_naturality f.1.left
    (by rw [← Category.assoc, hfW]) hFW hFB
  have nB : FB ≫ pullback.fst e g = pullback.fst e g ≫ FV := frob_naturality (pullback.fst e g)
    (by rw [← Category.assoc, pullback.condition, Category.assoc]) hFB hFV
  let νN : V2 ⟶ V0 := ⟨MorphismProperty.Over.homMk ν hνe trivial, by
    refine Over.OverMorphism.ext ?_
    change pullback.lift (w ≫ FW) (s' ≫ g) hv ≫ ν = Spec.map ψ
    rw [← cancel_mono RV]
    change pullback.lift (w ≫ FW) (s' ≫ g) hv ≫ pullback.lift μ (pullback.snd eW k) hμ ≫
      inv RV ≫ RV = Spec.map ψ ≫ RV
    rw [IsIso.inv_hom_id, Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, hRfst]
      change pullback.lift (w ≫ FW) (s' ≫ g) hv ≫ pullback.fst eW k ≫ f.1.left ≫
        pullback.fst e g = _
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, ← Category.assoc FW, nW,
        Category.assoc, nB, ← Category.assoc, ← Category.assoc, hwf, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc, hRsnd]
      exact h.symm⟩
  change (colimit.ι (shDiagram (s' ≫ g)) (op V0) ((Scheme.ΓSpecIso A).inv a)) ^ p ^ N = 0
  rw [← map_pow]
  refine (colimit.w_apply (shDiagram (s' ≫ g)) νN.op _).symm.trans ?_
  change colimit.ι (shDiagram (s' ≫ g)) (op V2) (ν.appTop ((Scheme.ΓSpecIso A).inv a ^ p ^ N)) = 0
  rw [← map_pow, ← frob_appTop_spec hFV, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    hνF]
  change colimit.ι (shDiagram (s' ≫ g)) (op V2) ((pullback.fst eW k ≫ f.1.left ≫
    pullback.fst e g).appTop _) = 0
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply]
  change colimit.ι (shDiagram (s' ≫ g)) (op V2) ((pullback.fst eW k).appTop
    (f.1.left.appTop ((bcFst g s' V0).appTop ((Scheme.ΓSpecIso A).inv a)))) = 0
  rw [hf0, map_zero, map_zero]

end Sandwich

section Main

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f']

end Main

end WeilConjectures.TraceFormula.Finiteness
end

end
