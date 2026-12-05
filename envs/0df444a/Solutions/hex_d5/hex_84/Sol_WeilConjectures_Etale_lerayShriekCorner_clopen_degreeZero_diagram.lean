-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_clopen_degreeZero_diagram
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T07:48:49.964919+00:00
-- url     : https://prove2.me/submissions/ccc05fde-6000-490c-83a3-59379f1284da

import Mathlib
import Definitions.hex_87.hex_2a.Def_WeilConjectures_Etale_OpenFiniteModelZeroIsoHeavy
import Theorems.hex_b9.hex_2d.Thm_WeilConjectures_Etale_lerayIndependentNatIso_clopenPair_degreeZero_diagram
import Theorems.hex_61.hex_0a.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_changeTotal
import Theorems.hex_00.hex_34.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_clopen_degreeZero_diagram
import Theorems.hex_8c.hex_26.Thm_WeilConjectures_Etale_lerayShriekCorner_finite_zero_app
import Theorems.hex_5c.hex_9d.Thm_WeilConjectures_Etale_c13_Co

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_clopen_degreeZero_diagram`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    LocallyProjective K i := by
  have h := ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem c13_chase {𝒞 : Type*} [Category* 𝒞]
    {O0 O1 O2 RelativeModel O4 O5 O6 O7 O8 O9 O10 O11 O12 O13 O14 O15 O16 : 𝒞}
    {c0 : O0 ⟶ O1} {HAll : O1 ⟶ O2} {Hr : O1 ⟶ RelativeModel} {HPhi : RelativeModel ⟶ O2} {hq' : O2 ⟶ O4} {ckq' : O4 ⟶ O5}
    {pckq' : O5 ⟶ O6} {hq : RelativeModel ⟶ O7} {Kφ : O7 ⟶ O4} {ckq : O7 ⟶ O8} {Kφ' : O8 ⟶ O5} {pckq : O8 ⟶ O9}
    {KQφ : O9 ⟶ O6} {hp0 : O0 ⟶ O10} {Ψ : O10 ⟶ O7} {cjp : O10 ⟶ O11} {pcjp : O11 ⟶ O12}
    {a1 : O12 ⟶ O13} {a2 : O13 ⟶ O14} {a3 : O14 ⟶ O15} {a4 : O15 ⟶ O16} {a5 : O16 ⟶ O8}
    {ckinv : O8 ⟶ O7} {E2PC : O12 ⟶ O6}
    (hL : HAll = Hr ≫ HPhi) (CR : c0 ≫ Hr ≫ hq = hp0 ≫ Ψ) (N1 : HPhi ≫ hq' = hq ≫ Kφ)
    (N2 : Kφ ≫ ckq' = ckq ≫ Kφ') (N3 : Kφ' ≫ pckq' = pckq ≫ KQφ)
    (hΨ : Ψ = (cjp ≫ pcjp ≫ a1 ≫ a2 ≫ a3) ≫ (a4 ≫ a5 ≫ ckinv))
    (hck : ckinv ≫ ckq = 𝟙 O8) (Co : a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ pckq ≫ KQφ = E2PC) :
    c0 ≫ HAll ≫ hq' ≫ ckq' ≫ pckq' = hp0 ≫ cjp ≫ pcjp ≫ E2PC := by
  subst hL hΨ
  simp only [Category.assoc]
  rw [reassoc_of% N1, reassoc_of% N2, N3, reassoc_of% CR, reassoc_of% hck, Co]

private theorem c13_readΨ {𝒞 : Type*} [Category* 𝒞] {O0 O1 O2 RelativeModel O4 O5 O6 O7 O8 O9 O10 O11 : 𝒞}
    {L : O0 ⟶ O1} {I : O0 ⟶ O2} {L0 : O2 ⟶ O1} {R1 : O1 ⟶ RelativeModel} {R2 : RelativeModel ⟶ O4} {R3 : O4 ⟶ O5}
    {b1 : O2 ⟶ O6} {b2 : O6 ⟶ O7} {b3 : O7 ⟶ O8} {St : O8 ⟶ O5}
    {a1 : O0 ⟶ O9} {a2 : O9 ⟶ O10} {a3 : O10 ⟶ O11} {Sn : O11 ⟶ O8} {SΨ : O11 ⟶ O5}
    (hx : L = I ≫ L0) (Rt : L0 ≫ R1 ≫ R2 ≫ R3 = b1 ≫ b2 ≫ b3 ≫ St)
    (Rn : I ≫ b1 ≫ b2 ≫ b3 = a1 ≫ a2 ≫ a3 ≫ Sn) (hS : Sn ≫ St = SΨ) :
    L ≫ R1 ≫ R2 ≫ R3 = a1 ≫ a2 ≫ a3 ≫ SΨ := by
  subst hx hS
  simp only [Category.assoc]
  rw [Rt, reassoc_of% Rn]

private theorem oz_app {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsClosedImmersion j]
    [IsFinite p] (Λ : SmallEtaleAbelianSheaf U) :
    (openFiniteModelZeroIso j p (2 * 0) rfl).hom.app Λ = (higherDirectImageZeroIso p).hom.app ((shriek j).obj Λ) ≫
      (PF p).map ((ShriekFin.clopenIso j).hom.app Λ) ≫ (PC j p).hom.app Λ := by
  simp [openFiniteModelZeroIso, openFiniteModelHigherZeroIso]

private theorem oz_app' {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsClosedImmersion j]
    [IsFinite p] (Λ : SmallEtaleAbelianSheaf U) :
    (openFiniteModelZeroIso j p (2 * (0 + 0)) rfl).hom.app Λ = (higherDirectImageZeroIso p).hom.app ((shriek j).obj Λ) ≫
      (PF p).map ((ShriekFin.clopenIso j).hom.app Λ) ≫ (PC j p).hom.app Λ := by
  simp [openFiniteModelZeroIso, openFiniteModelHigherZeroIso]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- The Leray corner for clopen finite models in degree zero is composition of pushforwards -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j] (p : P ⟶ S) [IsFinite p]
    (k : Y ⟶ Q) [IsOpenImmersion k] [IsClosedImmersion k] (q : Q ⟶ S) [IsFinite q]
    (i : X ⟶ M) [IsOpenImmersion i] [IsClosedImmersion i] (r : M ⟶ Y) [IsFinite r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (hrk : LocallyProjective K (r ≫ k)) (hp₀ : LocallyProjective K ((r ≫ k) ≫ q))
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ (0 : ℕ)) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    [∀ x, ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x))) = 0) (ν : D) :
    (lerayShriekCorner w j p k q i r hp hq hr h 0 0 ℓ hd hS G hG ht).hom.app ν ≫
      (RfShriek.higher k q (2 * 0)).map
        ((openFiniteModelZeroIso i r (2 * 0) rfl).hom.app (G.obj ν)) ≫
      (openFiniteModelZeroIso k q (2 * 0) rfl).hom.app ((smallEtalePushforward (i ≫ r)).obj (G.obj ν)) =
    (openFiniteModelZeroIso j p (2 * (0 + 0)) rfl).hom.app (G.obj ν) ≫
      eqToHom (congrArg (fun f => (smallEtalePushforward f).obj (G.obj ν))
        (h.trans (Category.assoc (i ≫ r) k q))) ≫
      (smallEtalePushforwardComp (i ≫ r) (k ≫ q)).inv.app (G.obj ν) := by
  have h₀ : i ≫ (r ≫ k) ≫ q = ((i ≫ r) ≫ k) ≫ q := by simp only [Category.assoc]
  have : LocallyOfFiniteType (((r ≫ k) ≫ q) ≫ w) := by
    rw [show ((r ≫ k) ≫ q) ≫ w = (r ≫ k) ≫ (q ≫ w) by simp only [Category.assoc]]; infer_instance
  have : LocallyOfFiniteType ((j ≫ p) ≫ w) := by
    rw [show (j ≫ p) ≫ w = j ≫ (p ≫ w) by simp only [Category.assoc]]; infer_instance
  have : LocallyOfFiniteType ((i ≫ (r ≫ k) ≫ q) ≫ w) := by
    rw [show (i ≫ (r ≫ k) ≫ q) ≫ w = i ≫ (((r ≫ k) ≫ q) ≫ w) by simp only [Category.assoc]]; infer_instance
  have h1 : LocallyProjective K (𝟙 M) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K (((r ≫ k) ≫ q) ≫ w) (𝟙 M)
  have Rn := lerayIndependentNatIso_clopenPair_degreeZero_diagram w j p i ((r ≫ k) ≫ q) hp hp₀ (h.trans h₀.symm) G hG ν
  have Rt := lerayProjectiveCompositionNatIso_clopen_degreeZero_diagram w i r k q hp₀ hq hr h1 hrk h₀ G hG ν
  dsimp only at Rn Rt
  have cj := lerayProjectiveCompositionNatIso_changeTotal w i ((r ≫ k) ≫ q) j p k q i r hp₀ hp hq hr h₀ h
    (G ⋙ Sp _ 0) hG
  have hx := congrArg (fun φ => φ.hom.app ν) cj
  simp only [Iso.trans_hom, NatTrans.comp_app] at hx

  rw [show @IsProper.instOfIsFinite _ _ ((r ≫ k) ≫ q)
        (@IsFinite.instCompScheme _ _ (r ≫ k) _ q
          (@IsFinite.instCompScheme _ _ r _ k ‹IsFinite r› (@IsFinite.instOfIsClosedImmersion _ _ k ‹IsClosedImmersion k›))
          ‹IsFinite q›) =
      @IsProper.instCompScheme _ _ _ (r ≫ k) q
        (@IsProper.instCompScheme _ _ _ r k (@IsProper.instOfIsFinite _ _ r ‹IsFinite r›)
          (@IsProper.instOfIsFinite _ _ k (@IsFinite.instOfIsClosedImmersion _ _ k ‹IsClosedImmersion k›)))
        (@IsProper.instOfIsFinite _ _ q ‹IsFinite q›) from rfl] at Rn
  rw [show @IsFinite.instIsIntegralHom _ _ ((r ≫ k) ≫ q)
        (@IsFinite.instCompScheme _ _ (r ≫ k) _ q
          (@IsFinite.instCompScheme _ _ r _ k ‹IsFinite r› (@IsFinite.instOfIsClosedImmersion _ _ k ‹IsClosedImmersion k›))
          ‹IsFinite q›) =
      @IsIntegralHom.instCompScheme _ _ _ (r ≫ k) q
        (@IsIntegralHom.instCompScheme _ _ _ r k (@IsFinite.instIsIntegralHom _ _ r ‹IsFinite r›)
          (@IsFinite.instIsIntegralHom _ _ k (@IsFinite.instOfIsClosedImmersion _ _ k ‹IsClosedImmersion k›)))
        (@IsFinite.instIsIntegralHom _ _ q ‹IsFinite q›) from rfl] at Rn
  rw [show WeilConjectures.PoincareDuality.TraceFK.instPreservesFiniteLimitsSmallEtaleAbelianSheafShriek i =
      c13rShriekLimits i from rfl] at Rn
  rw [show gnShriekLimits i = c13rShriekLimits i from rfl] at Rn
  rw [show gnShriekLimits j = c13rShriekLimits j from rfl] at Rn
  rw [show WeilConjectures.PoincareDuality.TraceFK.instPreservesFiniteLimitsSmallEtaleAbelianSheafShriek i =
      c13rShriekLimits i from rfl] at Rt
  rw [show gtShriekLimits i = c13rShriekLimits i from rfl] at Rt
  rw [show gtShriekLimits k =
      WeilConjectures.PoincareDuality.TraceFK.instPreservesFiniteLimitsSmallEtaleAbelianSheafShriek k from rfl] at Rt
  have hΨ := c13_readΨ hx Rt Rn (Functor.map_comp _ _ _).symm
  have CR := lerayShriekCorner_finite_zero_app w j p k q i r hp hq hr h ℓ hd hS G
    hG ht ν
    (((PF p).map ((ShriekFin.clopenIso j).hom.app (G.obj ν)) ≫
      (PC j p).hom.app (G.obj ν) ≫
      eqToHom (congrArg (fun f => (PF f).obj (G.obj ν)) (h.trans h₀.symm)) ≫
      (PC i ((r ≫ k) ≫ q)).inv.app (G.obj ν) ≫
      (PF ((r ≫ k) ≫ q)).map ((ShriekFin.clopenIso i).inv.app (G.obj ν))) ≫
    ((PC (r ≫ k) q).inv.app ((shriek i).obj (G.obj ν)) ≫
      (PF q).map ((PC r k).inv.app ((shriek i).obj (G.obj ν))) ≫
      (PF q).map ((ShriekFin.clopenIso k).inv.app ((PF r).obj ((shriek i).obj (G.obj ν)))))) hΨ
  rw [oz_app i r, oz_app k q, oz_app' j p]
  simp only [Category.assoc]
  have hck : (PF q).map ((ShriekFin.clopenIso k).inv.app ((PF r).obj ((shriek i).obj (G.obj ν)))) ≫
      (PF q).map ((ShriekFin.clopenIso k).hom.app ((PF r).obj ((shriek i).obj (G.obj ν)))) =
      𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  refine c13_chase (Functor.map_comp _ _ _) CR ((higherDirectImageZeroIso q).hom.naturality _) ?_
    ((PC k q).hom.naturality _) rfl hck
    (WeilConjectures.Etale.c13_Co i r k q (h.trans h₀.symm) (h.trans (Category.assoc (i ≫ r) k q)) (G.obj ν))
  rw [← Functor.map_comp]
  erw [(ShriekFin.clopenIso k).hom.naturality]
  rw [Functor.map_comp]
  rfl

end WeilConjectures.Etale
end

end
