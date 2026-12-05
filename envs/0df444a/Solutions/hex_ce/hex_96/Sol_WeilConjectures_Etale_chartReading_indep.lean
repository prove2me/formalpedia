-- Prove2me | solution 1 for WeilConjectures.Etale.chartReading_indep
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:15:43.052618+00:00
-- url     : https://prove2.me/submissions/257fd6f6-c640-4293-ab1d-16a6b3724008

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_4b.hex_87.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineTopLevelsHeavy2
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans
import Theorems.hex_67.hex_45.Thm_WeilConjectures_CurveTrace_Nonreduced_chartCoeff_shriek_transferCoeff
import Theorems.hex_32.hex_8d.Thm_WeilConjectures_CurveTrace_Nonreduced_curveTrace_transfer
import Theorems.hex_a2.hex_ca.Thm_WeilConjectures_CurveTrace_Nonreduced_nonreduced_curve_trace_construction
import Theorems.hex_13.hex_d3.Thm_WeilConjectures_CurveTrace_Nonreduced_relativeDimension_one_of_flat_quasiFinite_affineLine
import Theorems.hex_34.hex_6d.Thm_WeilConjectures_CurveTrace_Nonreduced_trace_bijective_of_isIntegral
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartReading_indep`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Gen

universe w w' u u' v v'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

theorem mapExactFunctor_id [EnoughInjectives C] {X Y : C} {n : ℕ} (x : Ext X Y n) :
    x.mapExactFunctor (𝟭 C) = x := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    rw [Ext.mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    obtain ⟨x', rfl⟩ := ExtMap.exists_comp_extClass x
    rw [Ext.mapExactFunctor_comp, ih x', Ext.mapExactFunctor_extClass]
    rfl

end Gen

section HFin

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

lemma HFinite_comp {A B : SmallEtaleAbelianSheaf Y} {r s n : ℕ}
    (w : SmallEtaleCohomology X ((smallEtalePushforward f).obj A) r) (v : Ext A B s)
    (h : r + s = n) :
    HFinite f B n (w.comp (v.mapExactFunctor (smallEtalePushforward f)) h) =
      (HFinite f A r w).comp v h := by
  simp only [HFinite, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.mk'_apply,
    extAdj_apply]
  rw [Ext.mapExactFunctor_comp, ← ExtMap.mapExactFunctor_comp_functor,
    Ext.comp_assoc_of_third_deg_zero,
    mapExactFunctor_natTrans _ _ (smallEtalePullbackPushforwardAdjunction f).counit v,
    mapExactFunctor_id, ← Ext.comp_assoc_of_second_deg_zero]
  exact (Ext.comp_assoc _ _ v (zero_add r) h (by omega)).symm

end HFin

end WeilConjectures.PoincareDuality.FinPush
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Etale.TraceFlat (supportedTrace)
open WeilConjectures.CurveTrace.Nonreduced

namespace WeilConjectures.Etale

private theorem cc_HFiniteEquiv_symm_natural {P Q : Scheme.{0}} (p : P ⟶ Q) [IsFinite p]
    {F G : SmallEtaleAbelianSheaf P} (ψ : F ⟶ G) (n : ℕ) (z : F.H n) :
    Sheaf.H.map ((smallEtalePushforward p).map ψ) n ((HFiniteEquiv p F n).symm z) =
      (HFiniteEquiv p G n).symm (Sheaf.H.map ψ n z) := by
  apply (HFiniteEquiv p G n).injective
  rw [AddEquiv.apply_symm_apply]
  change HFinite p G n (Sheaf.H.map ((smallEtalePushforward p).map ψ) n ((HFiniteEquiv p F n).symm z)) = _
  rw [Sheaf.H.map_apply, Sheaf.H.map_apply, ← Abelian.Ext.mapExactFunctor_mk₀, FinPush.HFinite_comp]
  have hz : HFinite p F n ((HFiniteEquiv p F n).symm z) = z := (HFiniteEquiv p F n).apply_symm_apply z
  rw [hz]

set_option backward.isDefEq.respectTransparency.types false in

private theorem cc_natural {U Q P : Scheme.{0}} (j : U ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] {F G : SmallEtaleAbelianSheaf P} (ψ : F ⟶ G)
    {W : SmallEtaleAbelianSheaf U} (κ : W ⟶ (smallEtalePullback (j ≫ p)).obj F) (z : (compactH j 2).obj W) :
    Sheaf.H.map ψ 2 (compactTransfer j p F ((compactH j 2).map κ z)) =
      compactTransfer j p G ((compactH j 2).map (κ ≫ (smallEtalePullback (j ≫ p)).map ψ) z) := by
  have hT : ∀ (H : SmallEtaleAbelianSheaf P) (lam : W ⟶ (smallEtalePullback (j ≫ p)).obj H),
      compactTransfer j p H ((compactH j 2).map lam z) =
        Sheaf.H.map ((smallEtalePushforward p).map ((shriek j).map lam) ≫ (supportedTrace j p).app H) 2
          ((HFiniteEquiv p ((shriek j).obj W) 2).symm z) := by
    intro H lam
    rw [Sheaf.H.map_comp_apply]
    exact (congrArg (Sheaf.H.map ((supportedTrace j p).app H) 2)
      (cc_HFiniteEquiv_symm_natural p ((shriek j).map lam) 2 z)).symm
  rw [hT, hT, ← Sheaf.H.map_comp_apply]
  refine congrArg (fun φ ↦ Sheaf.H.map φ 2 ((HFiniteEquiv p ((shriek j).obj W) 2).symm z)) ?_
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg _ ((supportedTrace j p).naturality ψ).symm

set_option backward.isDefEq.respectTransparency.types false in

private theorem cc_chart {k : Type} [Field k] [IsAlgClosed k] {X Y Q P : Scheme.{0}}
    (u : X ⟶ Y) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k)) [IsProper pY] [SmoothOfRelativeDimension 1 pY]
    (hYdense : DenseRange jY)
    [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y]
    (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p] (hXdense : DenseRange j)
    (h : j ≫ p = u ≫ jY) [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (q : Q ⟶ Spec (.of k)) (hq : p ≫ pY = q)
    [Flat (j ≫ q)] [LocallyOfFinitePresentation (j ≫ q)] [QuasiCompact (j ≫ q)]
    [IsSeparated (j ≫ q)] (hCurve : (j ≫ q).HasRelativeDimension 1)
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    (DX : Construction j q n hn) (DY : Construction jY pY n hn)
    {LX : SmallEtaleAbelianSheaf X} {LY : SmallEtaleAbelianSheaf Y} (θ : LY ⟶ mu Y n)
    (κ : LX ⟶ (smallEtalePullback (j ≫ p)).obj ((shriek jY).obj LY)) (z : (compactH j 2).obj LX) :
    trace DY (compactTransfer j p ((shriek jY).obj (mu Y n))
        ((compactH j 2).map (κ ≫ (smallEtalePullback (j ≫ p)).map ((shriek jY).map θ)) z)) =
      trace DX ((compactH j 2).map
        (κ ≫ (smallEtalePullback (j ≫ p)).map ((shriek jY).map θ) ≫ transferCoeff u jY j p h n) z) := by
  subst hq
  rw [curveTrace_transfer u jY pY hYdense j p hXdense h hCurve n hn DX DY, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

private theorem cc_eq {k : Type} [Field k] [IsAlgClosed k] {X Y Q P : Scheme.{0}}
    (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k)) [IsProper pY] [SmoothOfRelativeDimension 1 pY]
    (hYdense : DenseRange jY)
    [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y]
    (j : X ⟶ Q) [IsOpenImmersion j] (hXdense : DenseRange j) (q : Q ⟶ Spec (.of k))
    [Flat (j ≫ q)] [LocallyOfFinitePresentation (j ≫ q)] [QuasiCompact (j ≫ q)]
    [IsSeparated (j ≫ q)] (hCurve : (j ≫ q).HasRelativeDimension 1)
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (DX : Construction j q n hn) (DY : Construction jY pY n hn)
    (hinj : Function.Injective (trace DY))
    {LX : SmallEtaleAbelianSheaf X} {LY : SmallEtaleAbelianSheaf Y} (θ : LY ⟶ mu Y n) (hθ : IsIso θ)
    (ρ : LX ⟶ mu X n)
    (u : X ⟶ Y) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (pu : Q ⟶ P) [IsFinite pu] (hΓu : j ≫ pu = u ≫ jY) (hpu : pu ≫ pY = q)
    [Flat (j ≫ pu)] [LocallyOfFinitePresentation (j ≫ pu)]
    (κu : LX ⟶ (smallEtalePullback (j ≫ pu)).obj ((shriek jY).obj LY))
    (hu : κu ≫ (smallEtalePullback (j ≫ pu)).map ((shriek jY).map θ) ≫ transferCoeff u jY j pu hΓu n = ρ)
    (v : X ⟶ Y) [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    (pv : Q ⟶ P) [IsFinite pv] (hΓv : j ≫ pv = v ≫ jY) (hpv : pv ≫ pY = q)
    [Flat (j ≫ pv)] [LocallyOfFinitePresentation (j ≫ pv)]
    (κv : LX ⟶ (smallEtalePullback (j ≫ pv)).obj ((shriek jY).obj LY))
    (hv : κv ≫ (smallEtalePullback (j ≫ pv)).map ((shriek jY).map θ) ≫ transferCoeff v jY j pv hΓv n = ρ)
    (z : (compactH j 2).obj LX) :
    compactTransfer j pu ((shriek jY).obj LY) ((compactH j 2).map κu z) =
      compactTransfer j pv ((shriek jY).obj LY) ((compactH j 2).map κv z) := by
  have : IsIso ((shriek jY).map θ) := Functor.map_isIso _ _
  have hH : Function.Injective (Sheaf.H.map ((shriek jY).map θ) 2) := by
    refine Function.LeftInverse.injective (g := Sheaf.H.map (inv ((shriek jY).map θ)) 2) fun w ↦ ?_
    rw [← Sheaf.H.map_comp_apply, IsIso.hom_inv_id, Sheaf.H.map_id_apply]
  apply hH
  apply hinj
  rw [cc_natural j pu ((shriek jY).map θ) κu z, cc_natural j pv ((shriek jY).map θ) κv z,
    cc_chart u jY pY hYdense j pu hXdense hΓu q hpu hCurve n hn DX DY θ κu z,
    cc_chart v jY pY hYdense j pv hXdense hΓv q hpv hCurve n hn DX DY θ κv z, hu, hv]

private theorem cc_phi {k : Type} [Field k] {X Y : Scheme.{0}} (f : Y ⟶ X) (c : X ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n) :
    (smallEtalePullbackConstantIso f).inv.app (ZN n) ≫ (smallEtalePullback f).map (phi c n hζ) ≫
      muRestriction f n = phi (f ≫ c) n hζ := by
  have hid : CommRingCat.ofHom (RingHom.id k) = 𝟙 (CommRingCat.of k) := rfl
  have hh : f ≫ c = (f ≫ c) ≫ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    rw [hid, Spec.map_id, Category.comp_id]
  have hφ := flat_naturality f (phi c n hζ) (phi (f ≫ c) n hζ)
    (betaConst f (ZN n)) (betaMu f n) (phi_betaMu f c (f ≫ c) (RingHom.id k) hh n hζ hζ)
  rw [show flat f (betaConst f (ZN n)) = (constIso f (ZN n)).hom from
    ((adjG f).homEquiv _ _).symm_apply_apply _] at hφ
  have hφ' : (smallEtalePullback f).map (phi c n hζ) ≫ muRestriction f n =
      (constIso f (ZN n)).hom ≫ phi (f ≫ c) n hζ := hφ
  rw [hφ']
  exact (smallEtalePullbackConstantIso f).inv_hom_id_app_assoc _ _

set_option backward.isDefEq.respectTransparency.types false in

/-- Two charts read the same class through a common graph model -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (Polynomial K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    {x : X ⟶ Spec (.of K)} (c : Model x) (hc : LocallyProjective K c.p) (hd : DenseRange c.j)
    (pu : c.P ⟶ P1 K) [IsFinite pu] (hΓu : c.j ≫ pu = u ≫ P1.ιU K) (hpu : pu ≫ P1.π K = c.p)
    [Flat (c.j ≫ pu)] [LocallyOfFinitePresentation (c.j ≫ pu)]
    (pv : c.P ⟶ P1 K) [IsFinite pv] (hΓv : c.j ≫ pv = v ≫ P1.ιU K) (hpv : pv ≫ P1.π K = c.p)
    [Flat (c.j ≫ pv)] [LocallyOfFinitePresentation (c.j ≫ pv)]
    (ν : ℕ) (z : (compactH c.j 2).obj ((CurveTr.Dsh ℓ X).obj ν)) :
    (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
        ((affineLineTop ℓ hℓ K).hom.app ν)
        (higherFibreClass (P1.π K) (𝟙 (Spec (.of K))) 2 _
          (compactTransfer c.j pu
            ((shriek (P1.ιU K)).obj ((CurveTr.Dsh ℓ (Spec (.of (Polynomial K)))).obj ν))
            ((compactH c.j 2).map (chartCoeff u (P1.ιU K) c.j pu hΓu ((CurveTr.Lseq ℓ).obj ν)) z))) =
      (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
        ((affineLineTop ℓ hℓ K).hom.app ν)
        (higherFibreClass (P1.π K) (𝟙 (Spec (.of K))) 2 _
          (compactTransfer c.j pv
            ((shriek (P1.ιU K)).obj ((CurveTr.Dsh ℓ (Spec (.of (Polynomial K)))).obj ν))
            ((compactH c.j 2).map (chartCoeff v (P1.ιU K) c.j pv hΓv ((CurveTr.Lseq ℓ).obj ν)) z))) := by
  have hℓ0 : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  have : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ hℓ0⟩
  have hn : ((ℓ ^ (ν + 1) : ℕ) : K) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ
  have : NeZero ((ℓ ^ (ν + 1) : ℕ) : K) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (ℓ ^ (ν + 1))
  have : SmoothOfRelativeDimension 1 (P1.ιU K ≫ P1.π K) := by
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU K ≫ P1.π K))
  have hdY : DenseRange (P1.ιU K) :=
    (P1.ιU K).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have hxu : c.j ≫ c.p = u ≫ P1.ιU K ≫ P1.π K := by rw [← hpu, reassoc_of% hΓu]
  have hxv : c.j ≫ c.p = v ≫ P1.ιU K ≫ P1.π K := by rw [← hpv, reassoc_of% hΓv]
  have : Flat (c.j ≫ c.p) := by rw [hxu]; infer_instance
  have : LocallyOfFinitePresentation (c.j ≫ c.p) := by rw [hxu]; infer_instance
  have : QuasiCompact (c.j ≫ c.p) := (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr inferInstance
  have : IsSeparated (c.j ≫ c.p) := inferInstance
  have hCurve : (c.j ≫ c.p).HasRelativeDimension 1 := by
    rw [hxu]; exact relativeDimension_one_of_flat_quasiFinite_affineLine u (P1.ιU K ≫ P1.π K)
  have : QuasiCompact (P1.ιU K ≫ P1.π K) :=
    (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr inferInstance
  have hCurveY : (P1.ιU K ≫ P1.π K).HasRelativeDimension 1 := by
    simpa only [Category.id_comp] using
      relativeDimension_one_of_flat_quasiFinite_affineLine (𝟙 (Spec (.of (Polynomial K)))) (P1.ιU K ≫ P1.π K)
  obtain ⟨DX⟩ := nonreduced_curve_trace_construction (c.j ≫ c.p) hCurve c.j c.p rfl hd (ℓ ^ (ν + 1)) hn
  obtain ⟨DY⟩ := nonreduced_curve_trace_construction (P1.ιU K ≫ P1.π K) hCurveY (P1.ιU K) (P1.π K) rfl hdY
    (ℓ ^ (ν + 1)) hn
  have hinj : Function.Injective (trace DY) := (trace_bijective_of_isIntegral DY).1
  have hu := (chartCoeff_shriek_transferCoeff u (P1.ιU K) c.j pu hΓu ((CurveTr.Lseq ℓ).obj ν) (ℓ ^ (ν + 1))
    (phi (P1.ιU K ≫ P1.π K) (ℓ ^ (ν + 1)) hζ)).trans
      ((cc_phi u (P1.ιU K ≫ P1.π K) (ℓ ^ (ν + 1)) hζ).trans
        (congrArg (fun s ↦ phi s (ℓ ^ (ν + 1)) hζ) hxu.symm))
  have hv := (chartCoeff_shriek_transferCoeff v (P1.ιU K) c.j pv hΓv ((CurveTr.Lseq ℓ).obj ν) (ℓ ^ (ν + 1))
    (phi (P1.ιU K ≫ P1.π K) (ℓ ^ (ν + 1)) hζ)).trans
      ((cc_phi v (P1.ιU K ≫ P1.π K) (ℓ ^ (ν + 1)) hζ).trans
        (congrArg (fun s ↦ phi s (ℓ ^ (ν + 1)) hζ) hxv.symm))
  have key := cc_eq (P1.ιU K) (P1.π K) hdY c.j hd c.p hCurve (ℓ ^ (ν + 1)) hn DX DY hinj
    (LX := (CurveTr.Dsh ℓ X).obj ν) (LY := (CurveTr.Dsh ℓ (Spec (.of (Polynomial K)))).obj ν)
    (phi (P1.ιU K ≫ P1.π K) (ℓ ^ (ν + 1)) hζ) (phi_isIso _ _ _) (phi (c.j ≫ c.p) (ℓ ^ (ν + 1)) hζ)
    u pu hΓu hpu (chartCoeff u (P1.ιU K) c.j pu hΓu ((CurveTr.Lseq ℓ).obj ν)) hu
    v pv hΓv hpv (chartCoeff v (P1.ιU K) c.j pv hΓv ((CurveTr.Lseq ℓ).obj ν)) hv z
  rw [key]

end WeilConjectures.Etale
end

end
