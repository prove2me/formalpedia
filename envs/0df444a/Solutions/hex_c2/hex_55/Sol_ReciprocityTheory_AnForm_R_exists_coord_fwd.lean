-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.exists_coord_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:01:46.284325+00:00
-- url     : https://prove2.me/submissions/51d48789-9699-4228-8d4d-9c0240118a21

import Definitions.hex_6e.hex_2a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLoc
import Definitions.hex_51.hex_95.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FromSpecResidueFieldAppTopIso
import Definitions.hex_0c.hex_7d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_SecHomSurjective
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Theorems.hex_42.hex_cc.Thm_ReciprocityTheory_AnForm_R_AffPres_secHom_C
import Theorems.hex_08.hex_b9.Thm_ReciprocityTheory_AnForm_R_AffPres_secHom_surjective
import Theorems.hex_4e.hex_07.Thm_ReciprocityTheory_AnForm_R_AffPres_val_secHom
import Theorems.hex_4d.hex_f6.Thm_ReciprocityTheory_AnForm_R_exists_ratio_core
import Theorems.hex_8d.hex_ba.Thm_ReciprocityTheory_AnForm_R_val_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open AlgebraicGeometry CategoryTheory MvPolynomial
noncomputable section
variable {W X : Scheme.{0}} {sW : W ⟶ Spec (.of ℂ)} {sX : X ⟶ Spec (.of ℂ)}
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution (π : W ⟶ X) (hπ : π ≫ sX = sW) [LocallyOfFiniteType sW]
    [LocallyOfFiniteType sX] (PW : AffPres sW) (V : X.Opens) {σ : Type} [Finite σ]
    (u : σ → Γ(X, V)) (x : W) (hxW : x ∈ PW.V) (hxV : π.base x ∈ V)
    (hc : IsClosed ({x} : Set W)) :
    ∃ O : W.Opens, x ∈ O ∧ O ≤ PW.V ⊓ π ⁻¹ᵁ V ∧
      ∃ (q : MvPolynomial (Fin PW.n) ℂ) (F : σ → MvPolynomial (Fin PW.n) ℂ),
        eval (PW.coord x hxW) q ≠ 0 ∧
        ∀ (y : W) (hyW : y ∈ PW.V) (hyV : π.base y ∈ V), y ∈ O → IsClosed ({y} : Set W) →
          eval (PW.coord y hyW) q ≠ 0 ∧
          ∀ t, val sX (u t) (π.base y) hyV * eval (PW.coord y hyW) q =
            eval (PW.coord y hyW) (F t) := by
  have : IsAffine PW.V.toScheme := IsAffine.of_isIso PW.iso.hom
  have hV : IsAffineOpen PW.V := this
  let u' : Fin PW.n → Γ(W, PW.V) := fun j => PW.secHom (MvPolynomial.X j)
  have hu' : ∀ a : Γ(W, PW.V), ∃ F : MvPolynomial (Fin PW.n) ℂ,
      a = eval₂ (constSec sW PW.V) u' F := by
    intro a
    obtain ⟨f, rfl⟩ := PW.secHom_surjective a
    refine ⟨f, ?_⟩
    conv_lhs => rw [← MvPolynomial.eval₂_eta f]
    rw [eval₂_comp_left]
    congr 1
    ext c
    exact PW.secHom_C c
  have hxW' : (𝟙 W : W ⟶ W).base x ∈ PW.V := hxW
  obtain ⟨O, hxO, hO, q, F, hq, hF⟩ := exists_ratio_core sW sW (𝟙 W) (Category.id_comp _) PW.V hV
    u' hu' (PW.V ⊓ π ⁻¹ᵁ V) (fun t => π.appLE V (PW.V ⊓ π ⁻¹ᵁ V) inf_le_right (u t)) x
    ⟨hxW, hxV⟩ hxW' hc (by rw [Scheme.Hom.stalkMap_id]; exact fun z => ⟨z, rfl⟩)
  have hcoord : ∀ (y : W) (hyW : y ∈ PW.V) (h : (𝟙 W : W ⟶ W).base y ∈ PW.V),
      IsClosed ({y} : Set W) → (fun a => val sW (u' a) ((𝟙 W : W ⟶ W).base y) h) = PW.coord y hyW := by
    intro y hyW h hcy
    funext j
    change val sW (PW.secHom (MvPolynomial.X j)) y hyW = _
    rw [PW.val_secHom y hyW hcy, eval_X]
  refine ⟨O, hxO, fun y hy => (hO hy).1, q, F, ?_, ?_⟩
  · rw [← hcoord x hxW hxW' hc]
    exact hq
  · intro y hyW hyV hyO hcy
    have hyW' : (𝟙 W : W ⟶ W).base y ∈ PW.V := hyW
    obtain ⟨h1, h2⟩ := hF y ⟨hyW, hyV⟩ hyW' hyO hcy
    rw [hcoord y hyW hyW' hcy] at h1 h2
    refine ⟨h1, fun t => ?_⟩
    rw [← h2 t, (val_comp sW sX π hπ inf_le_right (u t) y ⟨hyW, hyV⟩ hcy).2]
end ReciprocityTheory.AnForm.R
