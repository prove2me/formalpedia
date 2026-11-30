-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTw.flag_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:33:33.917387+00:00
-- url     : https://prove2.me/submissions/a1449aac-ee84-4c68-927e-991dfc40c8ce

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_0a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMap
import Definitions.hex_72.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptCompare
import Theorems.hex_3c.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_dual_epi
import Theorems.hex_74.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_cart_eig
import Theorems.hex_94.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_eps_base
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieTw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F}
variable {Y : Model Xo c β} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type}
  {y : (Σ k, J k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.LieTw
theorem _root_.solution (A : HodgeCpt Y S y) (Fl : A.Flag) (c₀ : c.F →+* A.Ω₀) (hc : A.cst = A.fn.comp c₀)
    (s : CMType H ⊕ CMType H) (e : Fl.Li₀) : e ∈ Fl.V₀ s ↔
      ∀ a, (Fl.M₀.pt e).left ≫ (Y.t.act.act a).left =
        spMap (epsMul (c₀ (labelEmb c s a))) ≫ (Fl.M₀.pt e).left := by
  rw [Fl.V₀_mem]
  have key : ∀ a, (A.ρ a (Fl.j e) = A.emb s a • Fl.j e) ↔ (Fl.M₀.pt e).left ≫ (Y.t.act.act a).left =
      spMap (epsMul (c₀ (labelEmb c s a))) ≫ (Fl.M₀.pt e).left := by
    intro a
    have hσ : A.emb s a = A.fn (c₀ (labelEmb c s a)) := by
      show A.cst (labelEmb c s a) = _
      rw [hc]
      rfl
    have s1 : (A.ρ a (Fl.j e) = A.emb s a • Fl.j e) ↔ (A.M.pt (Fl.j e)).left ≫ (A.t.act.act a).left =
        spMap (epsMul (A.emb s a)) ≫ (A.M.pt (Fl.j e)).left := by
      have ha : A.M.pt (A.ρ a (Fl.j e)) = A.M.pt (Fl.j e) ≫ A.t.act.act a := A.act a (Fl.j e)
      constructor
      · intro h
        rw [h] at ha
        have := congrArg (fun w => w.left) ha
        rw [← Over.comp_left]
        exact this.symm.trans (A.M.smul _ _)
      · intro h
        apply A.M.inj
        apply Over.OverMorphism.ext
        rw [ha, A.M.smul, Over.comp_left]
        exact h
    have hq := Fl.j_pt e
    have s2 := cart_eig A.m.cart.1 (A.t.act.act a) _ (A.m.act a) (A.M.pt (Fl.j e)).left
      (spMap (epsMul (A.emb s a))) (eps_base _ _ A.ξ (Over.w (A.M.pt (Fl.j e))) _)
    have e3 : spMap (epsMul (A.fn (c₀ (labelEmb c s a)))) ≫ spMap (dualMap A.fn) ≫ (Fl.M₀.pt e).left =
        spMap (dualMap A.fn) ≫ spMap (epsMul (c₀ (labelEmb c s a))) ≫ (Fl.M₀.pt e).left := by
      rw [← Category.assoc, sp_eps_dual A.fn, Category.assoc]
    rw [s1, s2, hq, hσ, e3, Category.assoc]
    haveI := dual_epi A.fn
    exact cancel_epi (spMap (dualMap A.fn))
  constructor
  · intro h a
    refine (key a).1 ?_
    have := (Submodule.mem_iInf _).1 h a
    rw [LinearMap.mem_ker] at this
    simpa [sub_eq_zero] using this
  · intro h
    refine (Submodule.mem_iInf _).2 fun a => ?_
    rw [LinearMap.mem_ker]
    simpa [sub_eq_zero] using (key a).2 (h a)
end GlobalTheory.CompanionTheory.Ar.LieTw
