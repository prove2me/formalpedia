-- Prove2me | solution 1 for GlobalTheory.ThetaExtend.isActOf_congr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:33:48.002916+00:00
-- url     : https://prove2.me/submissions/577f2149-8354-4177-af38-9660ed0a9470

import Mathlib
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniversalBasisMoveBaseChange
import Definitions.hex_ae.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsTorsFrameOfSymLift
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedFibreThroughIso
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_c9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoThrough
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_f5.hex_d6.Thm_GlobalTheory_VVRank_isTwistPull_of_sv
import Theorems.hex_17.hex_e7.Thm_GlobalTheory_VVRank_sv_of_isTwistPull
import Theorems.hex_c9.hex_d0.Thm_P2M_GlobalTheory_SymLiftOdd_comp_pow__fae19791c0f2
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_3b.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_isAb_pullback
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymLiftOdd
section General
variable {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
theorem exists_const (hL : L.IsLB) {S₀ : Scheme.{0}} (p : Y ⟶ S₀) (e : S₀ ⟶ Y) (he : e ≫ p = 𝟙 _)
    (hp : Function.Surjective p.appTop.hom)
    (hF : ∀ (U : Type) [CommGroup U] (h : (Y ⟶ X) → U), ∏ k, h (φ k) ^ ε k = 1)
    {u : LB.Gen (LB.LinComb L φ ε)} (hu : u.IsGen) :
    ∃ a : Γ(S₀, ⊤)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J), Good L z J → val u r z J = gm (r ≫ p) z ⊤ a := by
  obtain ⟨t, -, hv⟩ := exists_gen hL (K' := PEmpty) (φ' := PEmpty.elim) (ε' := PEmpty.elim)
    (fun U _ h => (hF U h).trans (Fintype.prod_empty _).symm) u hu
  have le : (⊤ : Y.Opens) ≤ LB.wchart L (PEmpty.elim : PEmpty → (Y ⟶ X)) PEmpty.elim := fun _ _ =>
    Set.mem_iInter.2 fun k => k.elim
  obtain ⟨a, ha⟩ := hp (res le (t.s PEmpty.elim)).val
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z),
      (gm r z ⊤ (res le (t.s PEmpty.elim))).val = gs (r ≫ p) z ⊤ a := fun Z r z =>
    (gs_unit r z ⊤ trivial _).symm.trans ((congrArg (gs r z ⊤) ha.symm).trans (gs_pull r p z ⊤ trivial a))
  refine ⟨pullU e ⊤ (res le (t.s PEmpty.elim)), fun Z r z J hJ => ?_⟩
  rw [← hv Z r z J hJ, val_of t r z J PEmpty.elim (fun k => k.elim)]
  refine (gm_res r z le trivial _).symm.trans (Eq.trans ?_ (gm_pull (r ≫ p) e z ⊤ trivial _).symm)
  apply Units.ext
  rw [key, key, Category.assoc, he, Category.comp_id]
end General
end GlobalTheory.SymLiftOdd
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymLiftOdd
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left}
theorem surj_fst (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (T : Over S) :
    Function.Surjective (fst T A).left.appTop.hom := by
  have h1 : Function.Surjective (snd A T).left.appTop.hom := (hG _ _ (TLinPf.isAb_pullback T.hom A hA)).2
  have h2 : Function.Surjective (lift (snd T A) (fst T A)).left.appTop.hom := by
    have e : (lift (snd T A) (fst T A)).left ≫ (lift (snd A T) (fst A T)).left = 𝟙 _ :=
      congrArg (fun q => q.left) (show lift (snd T A) (fst T A) ≫ lift (snd A T) (fst A T) = 𝟙 _ by ext <;> simp)
    intro v
    refine ⟨(lift (snd A T) (fst A T)).left.appTop.hom v, ?_⟩
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e]
    simp
  have e : (fst T A).left = (lift (snd T A) (fst T A)).left ≫ (snd A T).left := by
    rw [← Over.comp_left, lift_snd]
  rw [e, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.coe_comp]
  exact h2.comp h1
end GlobalTheory.SymLiftOdd
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymLiftOdd
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left}
theorem exists_constT (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {T : Over S} {K : Type} [Fintype K]
    {φ : K → ((T ⊗ A).left ⟶ A.left)} {ε : K → ℤ}
    (hF : ∀ (U : Type) [CommGroup U] (h : ((T ⊗ A).left ⟶ A.left) → U), ∏ k, h (φ k) ^ ε k = 1)
    {u : LB.Gen (LB.LinComb L φ ε)} (hu : u.IsGen) :
    ∃ a : Γ(T.left, ⊤)ˣ, ∀ (m : T ⊗ A ⟶ A) (y : (T ⊗ A).left) (J), Good L y J →
      val u (lift (fst T A) m).left y J = gm (fst T A).left y ⊤ a := by
  obtain ⟨a, ha⟩ := exists_const hL (fst T A).left (lift (𝟙 T) (1 : T ⟶ A)).left
    (by rw [← Over.comp_left, lift_fst]; rfl) (surj_fst hG hA T) hF hu
  exact ⟨a, fun m y J hJ => by rw [ha _ _ y J hJ, ← Over.comp_left, lift_fst]⟩
end GlobalTheory.SymLiftOdd
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymLiftOdd
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left}
variable {T : Over S} {k : ℤ}
theorem exists_ratio (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {K : Type} [Fintype K]
    {φ : K → ((T ⊗ A).left ⟶ A.left)} {ε : K → ℤ} {u u' : LB.Gen (LB.LinComb L φ ε)} (hu : u.IsGen) (hu' : u'.IsGen) :
    ∃ c : Γ(T.left, ⊤)ˣ, ∀ (m : T ⊗ A ⟶ A) (y : (T ⊗ A).left) (J), Good L y J →
      val u (lift (fst T A) m).left y J = val u' (lift (fst T A) m).left y J * gm (fst T A).left y ⊤ c := by
  obtain ⟨c, hc⟩ := exists_constT hG hA hL (fun U _ h => (Fintype.prod_sum_type _).trans (by
      simp only [Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib, mul_inv_cancel]))
    (DVR.mulGen_isGen L _ _ _ _ u (LB.invGen L _ _ u') hu (DVR.invGen_isGen _ _ _ _ hu'))
  refine ⟨c, fun m y J hJ => ?_⟩
  rw [← hc m y J hJ, val_mul hJ, val_inv, mul_comm, inv_mul_cancel_right]
end GlobalTheory.SymLiftOdd
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymLiftOdd
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left}
variable {T : Over S} {k : ℤ}
theorem id_eq_lift : 𝟙 (T ⊗ A).left = (lift (fst T A) (snd T A)).left := by rw [lift_fst_snd]; rfl
end GlobalTheory.SymLiftOdd
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymLiftOdd
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left}
variable {T : Over S} {k : ℤ}
theorem gm_powGen (θ : ThetaGrp A L k T) (n : ℕ) {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ A).left) (z : Z)
    (j : Fin n × Fin 2 → L.ι) (hj : r z ∈ LB.wchart L (powφ A θ.pt n) j) :
    gm r z (LB.wchart L (powφ A θ.pt n) j) ((powGen A L k θ n).s j) =
      ∏ j₀ : Fin n, gm r z (LB.wchart L (fun b => (translT A (θ.pt ^ (j₀ : ℕ))).left ≫
            (![(snd T A).left, (translPt A θ.pt).left] b)) (fun b => j (j₀, b)))
        ((LB.pullGen L ![(snd T A).left, (translPt A θ.pt).left] ![k, -k] θ.φ
          (translT A (θ.pt ^ (j₀ : ℕ))).left).s (fun b => j (j₀, b))) := by
  unfold powGen
  refine (map_prod (gm r z (LB.wchart L (powφ A θ.pt n) j)) _ (Finset.univ : Finset (Fin n))).trans
    (Finset.prod_congr rfl fun j₀ _ => ?_)
  exact gm_res r z (V := LB.wchart L (powφ A θ.pt n) j) _ hj _
end GlobalTheory.SymLiftOdd
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymLiftOdd
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left}
theorem lift_translT {T : Over S} (x : T ⟶ A) (m : T ⊗ A ⟶ A) :
    lift (fst T A) m ≫ translT A x = lift (fst T A) ((fst T A ≫ x) * m) := by
  rw [translT, translPt, comp_lift, lift_fst, comp_lift_assoc, lift_fst_assoc, lift_snd]; rfl
end GlobalTheory.SymLiftOdd
end
end
section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y Y' Z : Scheme.{0}}
variable (L : LB X)
variable {L} {K K' : Type} [Fintype K] [Fintype K']
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymLiftOdd
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left}
variable {T : Over S} {k : ℤ}
theorem val_powGen (θ : ThetaGrp A L k T) (n : ℕ) {x : T ⟶ A} (hx : θ.pt = x)
    {y : (T ⊗ A).left} {J} (hJ : Good L y J) (m : T ⊗ A ⟶ A) :
    val (powGen A L k θ n) (lift (fst T A) m).left y J =
      ∏ j ∈ Finset.range n, thetaVal θ y J ((fst T A ≫ x) ^ j * m) := by
  subst hx
  rw [Finset.prod_range]
  refine (gm_powGen θ n _ y _ (hJ.mem _ _)).trans (Finset.prod_congr rfl fun j₀ _ => ?_)
  refine (val_pull hJ (φ := ![(snd T A).left, (translPt A θ.pt).left]) (ε := ![k, -k]) θ.φ
    (translT A (θ.pt ^ (j₀ : ℕ))).left (lift (fst T A) m).left).trans ?_
  rw [← Over.comp_left, lift_translT, comp_pow']; rfl
end GlobalTheory.SymLiftOdd
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymLiftOdd
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left}
theorem comp_inv' {T T' : Over S} (ρ : T' ⟶ T) (x : T ⟶ A) : ρ ≫ x⁻¹ = (ρ ≫ x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← MonObj.comp_mul, inv_mul_cancel, MonObj.comp_one])
end GlobalTheory.SymLiftOdd
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymLiftOdd
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left}
theorem lift_negT {T : Over S} (m : T ⊗ A ⟶ A) :
    lift (fst T A) m ≫ negT A T = lift (fst T A) m⁻¹ := by
  rw [negT, comp_lift, lift_fst, lift_snd_assoc]; rfl
end GlobalTheory.SymLiftOdd
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymLiftOdd
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left}
variable {T : Over S} {k : ℤ}
theorem val_symGen (θ : ThetaGrp A L k T) (nu : LB.Gen (negLB A L k T)) {x : T ⟶ A} (hx : θ.pt = x)
    {y : (T ⊗ A).left} {J} (hJ : Good L y J) (m : T ⊗ A ⟶ A) :
    val (symGen A L k θ nu) (lift (fst T A) m).left y J =
      thetaVal θ y J ((fst T A ≫ x)⁻¹ * m) * negVal nu y J m *
        (thetaVal θ y J m⁻¹ * (negVal nu y J ((fst T A ≫ x)⁻¹ * m))⁻¹) := by
  subst hx
  have e₁ : (lift (fst T A) m).left ≫ (translT A θ.pt⁻¹).left = (lift (fst T A) ((fst T A ≫ θ.pt)⁻¹ * m)).left := by
    rw [← Over.comp_left, lift_translT, comp_inv']
  have e₂ : (lift (fst T A) m).left ≫ (negT A T).left = (lift (fst T A) m⁻¹).left := by
    rw [← Over.comp_left, lift_negT]
  refine (val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
    ((val_pull hJ _ _ _).trans ?_) rfl)) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_pull hJ _ _ _).trans ?_)
    ((val_inv _ _).trans (congrArg (·⁻¹) ((val_pull hJ _ _ _).trans ?_))))))
  · rw [e₁]; rfl
  · rw [e₂]; rfl
  · rw [e₁]; rfl
end GlobalTheory.SymLiftOdd
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymLiftOdd
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left}
variable {T : Over S} {k : ℤ}
theorem symLift_unique (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {n : ℕ} (hn : Odd n) {x : T ⟶ A}
    (θ θ' : ThetaGrp A L k T) (h : SymLift A L k n x θ) (h' : SymLift A L k n x θ') :
    LB.Gen.Corr L _ _ _ _ θ.φ θ'.φ := by
  obtain ⟨p, φ, hφ⟩ := θ
  obtain ⟨p', φ', hφ'⟩ := θ'
  obtain rfl : p = x := h.pt_eq
  obtain rfl : p' = p := h'.pt_eq
  obtain ⟨nu, hnu, hs⟩ := h.sym
  obtain ⟨nu', hnu', hs'⟩ := h'.sym
  obtain ⟨c, hc⟩ := exists_ratio hG hA hL hφ hφ'
  obtain ⟨d, hd⟩ := exists_ratio hG hA hL hnu hnu'
  refine corr_of_val hL fun y J hJ => ?_
  have hc' : ∀ m, thetaVal ⟨p', φ, hφ⟩ y J m = thetaVal ⟨p', φ', hφ'⟩ y J m * gm (fst T A).left y ⊤ c :=
    fun m => hc m y J hJ
  have hd' : ∀ m, negVal nu y J m = negVal nu' y J m * gm (fst T A).left y ⊤ d := fun m => hd m y J hJ
  have s₁ := (val_symGen _ nu rfl hJ (snd T A)).symm.trans ((val_corr hJ hs _).trans (val_one _))
  have s₂ := (val_symGen _ nu' rfl hJ (snd T A)).symm.trans ((val_corr hJ hs' _).trans (val_one _))
  have q₁ := (val_powGen _ n rfl hJ (snd T A)).symm.trans ((val_corr hJ h.pow_eq _).trans (val_one _))
  have q₂ := (val_powGen _ n rfl hJ (snd T A)).symm.trans ((val_corr hJ h'.pow_eq _).trans (val_one _))
  rw [Finset.prod_congr rfl fun j _ => hc' _, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at q₁
  rw [hc', hc', hd', hd'] at s₁
  have c2 : gm (fst T A).left y ⊤ c ^ 2 = 1 := by
    apply Additive.ofMul.injective
    replace s₁ := congrArg Additive.ofMul s₁
    replace s₂ := congrArg Additive.ofMul s₂
    simp only [ofMul_mul, ofMul_pow, ofMul_inv, ofMul_one] at s₁ s₂ ⊢
    linear_combination (norm := module) s₁ - s₂
  have cn : gm (fst T A).left y ⊤ c ^ n = 1 := (_root_.one_mul _).symm.trans ((congrArg (· * _) q₂.symm).trans q₁)
  obtain ⟨l, rfl⟩ := hn
  rw [pow_succ, pow_mul, c2, one_pow, _root_.one_mul] at cn
  have := hc (snd T A) y J hJ
  rw [cn, _root_.mul_one, ← id_eq_lift] at this
  exact this
end GlobalTheory.SymLiftOdd
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaExtend
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam GlobalTheory.GlobalLift
open GlobalTheory.ThetaReal GlobalTheory.UnivBasisMove
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S}
theorem solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {k : ℤ} {q : ℕ} (hq : Odd q) {x : T ⟶ A}
    {θ θ' : ThetaGrp A L k T} (H : SymLift A L k q x θ) (H' : SymLift A L k q x θ') {s s' : LB.Sec (LPow A L k T)}
    (h : IsActOf A L k θ s s') : IsActOf A L k θ' s s' := by
  refine VVRank.isTwistPull_of_sv A hL θ'.isGen fun z J hJ => ?_
  have e := val_corr hJ (SymLiftOdd.symLift_unique hG hA hL hq θ θ' H H') (𝟙 _)
  refine (VVRank.sv_of_isTwistPull A h (𝟙 _) z hJ).trans (congrArg₂ (· * ·) (congrArg Units.val e) ?_)
  rw [H.pt_eq, H'.pt_eq]
