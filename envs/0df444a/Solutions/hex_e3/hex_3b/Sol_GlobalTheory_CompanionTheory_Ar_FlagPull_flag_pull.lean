-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.flag_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:52:40.393448+00:00
-- url     : https://prove2.me/submissions/4a855e4a-ed3b-4d1e-b4d9-a745e6251620

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Theorems.hex_93.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_pull_isFlagVB
import Theorems.hex_6c.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_gr_gen_pull
import Theorems.hex_fd.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_isDegOn_pull
import Theorems.hex_79.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_genericFlag_pull
import Theorems.hex_8f.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_mono_of_isCptGen
import Theorems.hex_cc.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_exists_iso
import Theorems.hex_ba.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_hom_ext_of_pullback
import Theorems.hex_c2.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_mem_eigSp_iff
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_3c.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_map_genPt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω Ω' : Type) [Field Ω] [Field Ω'] (i : Ω →+* Ω') (K K' : Type) [Fintype K] [Fintype K'] (J : K → Type) (J' : K' → Type) [∀ k, Fintype (J k)] [∀ k, Fintype (J' k)] (y : (Σ k, J k) → Ω) (y' : (Σ k, J' k) → Ω') (A : HodgeCpt Y S y) (A' : HodgeCpt Y S y') (h : A'.X ⟶ A.X) (j : A.Li →+ A'.Li) (m : SABMap A'.t A.t h) (κ : K → K') (v : (Σ k, J k) → (Σ k, J' k)) (Fl : A.Flag), AI.I1.IsBlockMap κ v → (∀ q, y' (v q) = i (y q)) → GlobalTheory.CompanionTheory.Ar.Dominates A'.ξ A.ξ h i → A'.f = h ≫ A.f → A'.m.φ = m.φ ≫ A.m.φ → A'.cst = i.comp A.cst → IsExtOver i j → (∀ w, (A'.M.pt (j w)).left ≫ m.φ = spMap (dualMap i) ≫ (A.M.pt w).left) → (∀ s, A'.V s = (A.V s).pull A'.ξ h j) → FiniteDimensional i.fieldRange Ω' → ∃ Fl' : A'.Flag, (∀ s k, Fl'.b s k = j (Fl.b s k)) ∧ Fl'.deg = Module.finrank i.fieldRange Ω' * Fl.deg ∧ (∃ (ψ : A.Ω₀ ≃+* A'.Ω₀) (θ : Fl.Li₀ ≃+ Fl'.Li₀), A'.fn.comp ψ.toRingHom = i.comp A.fn ∧ spMap ψ.toRingHom ≫ A.ξ₀ = A'.ξ₀ ∧ (∀ e, (Fl'.M₀.pt (θ e)).left = spMap (dualMap ψ.toRingHom) ≫ (Fl.M₀.pt e).left) ∧ ∀ e, Fl'.j (θ e) = j (Fl.j e)) ∧ ∀ xdeg e, Fl.RootLines xdeg e → Fl'.RootLines (fun r => AI.I1.pullDeg κ (xdeg r)) (fun r => i (e r)) := by
  intro E _ _ _ H D l Xo c O _ β Y S Ω Ω' _ _ i K K' _ _ J J' _ _ y y' A A' h j m κ v Fl hv hy hd hf hφ hcst hj hpt hV hfin
  haveI := hfin
  have hgen : genPt A.ξ₀ = genPt A'.ξ₀ := by
    have h1 := RegAtDom.map_genPt hd
    have h2 := RegAtDom.map_genPt A.fn_over
    have h3 := RegAtDom.map_genPt A'.fn_over
    rw [← h2, ← h3, ← h1, hf]
    rfl
  obtain ⟨ψ, hψ⟩ := exists_iso A.gen₀ A'.gen₀ hgen
  have hfn : A'.fn.comp ψ.toRingHom = i.comp A.fn := by
    haveI := mono_of_isCptGen A.gen₀
    have e1 : spMap A'.fn ≫ A'.ξ₀ = A'.ξ ≫ A'.f := A'.fn_over.symm
    have e2 : spMap A.fn ≫ A.ξ₀ = A.ξ ≫ A.f := A.fn_over.symm
    have e3 : A'.ξ ≫ h = spMap i ≫ A.ξ := hd
    have e4 : spMap (A'.fn.comp ψ.toRingHom) = spMap (i.comp A.fn) := by
      refine (cancel_mono A.ξ₀).1 ?_
      rw [spMap_comp, spMap_comp, Category.assoc, Category.assoc, hψ, e1, e2, hf, ← Category.assoc, e3,
        Category.assoc]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e4)
  letI mod' : Module A'.Ω₀ Fl.Li₀ := Module.compHom _ ψ.symm.toRingHom
  have hs : ∀ (a : A.Ω₀) (e : Fl.Li₀), ψ a • e = a • e := fun a e => by
    show ψ.symm (ψ a) • e = a • e
    rw [ψ.symm_apply_apply]
  have hρ : ∀ (a : 𝓞 E) (w : A.Li), j (A.ρ a w) = A'.ρ a (j w) := by
    intro a w
    apply A'.M.inj
    apply hom_ext_of_pullback m.cart.1
    have a1 : A.M.pt (A.ρ a w) = A.M.pt w ≫ A.t.act.act a := A.act a w
    have a2 : A'.M.pt (A'.ρ a (j w)) = A'.M.pt (j w) ≫ A'.t.act.act a := A'.act a (j w)
    calc (A'.M.pt (j (A.ρ a w))).left ≫ m.cm.F = spMap (dualMap i) ≫ (A.M.pt (A.ρ a w)).left := hpt _
      _ = spMap (dualMap i) ≫ (A.M.pt w).left ≫ (A.t.act.act a).left := by rw [a1]; rfl
      _ = ((A'.M.pt (j w)).left ≫ m.cm.F) ≫ (A.t.act.act a).left := by
          rw [show (A'.M.pt (j w)).left ≫ m.cm.F = _ from hpt w, Category.assoc]
      _ = (A'.M.pt (j w)).left ≫ (A'.t.act.act a).left ≫ m.cm.F := by rw [m.act, Category.assoc]
      _ = (A'.M.pt (A'.ρ a (j w))).left ≫ m.cm.F := by rw [a2, Over.comp_left, Category.assoc]
  have hb₀ : ∀ s, LinearIndependent Ω (Fl.b s) := by
    letI := A.fn.toAlgebra
    obtain ⟨_, _, _, _, _, hb, _⟩ := Fl.generic
    exact hb
  have hemb : ∀ s, A'.emb s = i.comp (A.emb s) := fun s => by
    simp only [HodgeCpt.emb]
    rw [hcst]
    rfl
  have hVgen : ∀ s w, j w ∈ A'.Vgen s ↔ w ∈ A.Vgen s := fun s w => by
    show j w ∈ eigSp A'.ρ (A'.emb s) ↔ w ∈ eigSp A.ρ (A.emb s)
    rw [hemb]
    exact mem_eigSp_iff hj _ _ _ hρ w
  let V₀' : CMType H ⊕ CMType H → Submodule A'.Ω₀ Fl.Li₀ := fun s =>
    { carrier := (Fl.V₀ s : Set Fl.Li₀)
      add_mem' := fun ha hb => (Fl.V₀ s).add_mem ha hb
      zero_mem' := (Fl.V₀ s).zero_mem
      smul_mem' := fun c x hx => (Fl.V₀ s).smul_mem (ψ.symm c) hx }
  have hsq : spMap (dualMap i) ≫ spMap (dualMap A.fn) = spMap (dualMap A'.fn) ≫ spMap (dualMap ψ.toRingHom) := by
    rw [← spMap_comp, ← spMap_comp, ← dualMap_comp, ← dualMap_comp, hfn]
  let Fl' : A'.Flag :=
    { b := fun s k => j (Fl.b s k)
      sub := fun s => by
        rw [hV s]
        exact pull_isFlagVB hd hj (Fl.sub s)
      Li₀ := Fl.Li₀
      acg := Fl.acg
      mod := mod'
      M₀ := transport ψ hψ hs Fl.M₀
      j := j.comp Fl.j
      j_pt := fun e => by
        show (A'.M.pt (j (Fl.j e))).left ≫ A'.m.φ =
          spMap (dualMap A'.fn) ≫ spMap (dualMap ψ.toRingHom) ≫ (Fl.M₀.pt e).left
        rw [hφ, ← Category.assoc, hpt, Category.assoc, Fl.j_pt, ← Category.assoc, hsq, Category.assoc]
      V₀ := V₀'
      V₀_mem := fun s e => (Fl.V₀_mem s e).trans (hVgen s _).symm
      deg := Module.finrank i.fieldRange Ω' * Fl.deg
      generic := genericFlag_pull A.fn A'.fn ψ i hfn hs Fl.j j hj Fl.V₀ V₀' (fun _ _ => Iff.rfl) Fl.b Fl.deg
        Fl.generic }
  refine ⟨Fl', fun _ _ => rfl, rfl, ⟨ψ, AddEquiv.refl _, hfn, hψ, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro xdeg e hR r
  refine isDegOn_pull hd A'.tie.gen A.tie.cover hv hy (fun p' hp => ?_) _ (hR r)
  have := gr_gen_pull hd hj (hb₀ _) (Fl.sub (HodgeCpt.rootIdx D r).1) p' hp (HodgeCpt.rootIdx D r).2
  rw [← hV] at this
  exact this
end GlobalTheory.CompanionTheory.Ar.FlagPull
