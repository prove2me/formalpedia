-- Prove2me | solution 1 for GlobalTheory.FibrePull.exists_fpts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:05:17.739758+00:00
-- url     : https://prove2.me/submissions/837349c1-c917-4bde-adc0-1269a9979812

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFptsPull
import Theorems.hex_6f.hex_a0.Thm_GlobalTheory_FibrePull_le_div_iff
import Theorems.hex_3c.hex_f1.Thm_GlobalTheory_FibrePull_exists_chart_pt
import Theorems.hex_a4.hex_55.Thm_GlobalTheory_FibrePull_toStkA_wv
import Theorems.hex_b3.hex_96.Thm_GlobalTheory_FibrePull_isUnit_wv
import Theorems.hex_d9.hex_2e.Thm_GlobalTheory_FibrePull_exists_frm
import Theorems.hex_d9.hex_6e.Thm_GlobalTheory_FibrePull_TransportedAlt_sval_eq
import Theorems.hex_bd.hex_b8.Thm_GlobalTheory_FibrePull_TransportedAlt_hasVal_iff
import Theorems.hex_48.hex_d7.Thm_GlobalTheory_FibrePull_TransportedAlt_eq_zero
import Theorems.hex_91.hex_f9.Thm_GlobalTheory_FibrePull_exists_thr_up
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.FibrePull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]
omit [StarRing (𝓞 E)]
namespace GlobalTheory.FibrePull
theorem _root_.solution {S S' : Scheme.{0}} {t : SAB H S} {t' : SAB H S'} {f : S' ⟶ S} (m : SABMap t' t f)
    (w : LB.Iso t'.PP.L (t.PP.L.pull m.φ)) (hw : IsRigIso m.cm t'.PP t.PP w) {F : Type} [Field F] {V : Type}
    [AddCommGroup V] {act : 𝓞 E → V → V} {I : ℕ → Type} {φ : ∀ j, I j → V → F} (y' : Sp F ⟶ S') (y : Sp F ⟶ S)
    (hy : y' ≫ f = y) (Θ : FPts act t y φ) : ∃ Θ' : FPts act t' y' φ,
      (∀ v, (Θ'.x v).left ≫ m.φ = (Θ.x v).left ∧ ∀ j j',
        ⊤ ≤ (Θ'.x v).left ⁻¹ᵁ (LB.div (t.PP.L.pull m.φ) t'.PP.L).U (fun _ => j, j') →
        Θ.τ v j = valR (Θ'.x v).left _ (w.s (fun _ => j, j')).val * Θ'.τ v j') ∧
      ∀ k ψ (p : Over.mk y ⟶ t.G) (p' : Over.mk y' ⟶ t'.G), p'.left ≫ m.φ = p.left → Θ.Lev k p ψ → Θ'.Lev k p' ψ := by
  subst hy
  have hL := t.PP.isLB
  have hL' := t'.PP.isLB
  let ρ : (Over.mk y' ⟶ t'.G) →* (Over.mk (y' ≫ f) ⟶ t.G) := pushHom m.cart (Over.mk y')
  have ρl : ∀ x, (ρ x).left = x.left ≫ m.φ := fun _ => rfl
  have inj : Function.Injective ρ := fun a b e => Over.OverMorphism.ext (m.cart.1.hom_ext
    (congrArg (fun q => q.left) e) ((Over.w a).trans (Over.w b).symm))
  have surj : Function.Surjective ρ := fun b =>
    ⟨Over.homMk (m.cart.1.lift b.left y' (Over.w b)) (m.cart.1.lift_snd _ _ _),
      Over.OverMorphism.ext (m.cart.1.lift_fst _ _ _)⟩
  choose x hx using fun v => surj (Θ.x v)
  have hxl : ∀ v, (x v).left ≫ m.φ = (Θ.x v).left := fun v => congrArg (fun q => q.left) (hx v)
  have sq : IsPullback (pullback.fst t'.G.hom y' ≫ m.φ) (pullback.snd t'.G.hom y') t.G.hom (y' ≫ f) :=
    (IsPullback.of_hasPullback t'.G.hom y').paste_horiz m.cart.1
  let h : pullback t'.G.hom y' ⟶ pullback t.G.hom (y' ≫ f) := sq.isoPullback.hom
  have hp : pullback.fst t'.G.hom y' ≫ m.φ = h ≫ pullback.fst t.G.hom (y' ≫ f) := sq.isoPullback_hom_fst.symm
  have f₁ : ∀ a : Over.mk y' ⟶ t'.G, fib a ≫ pullback.fst t'.G.hom y' = a.left := fun a => pullback.lift_fst _ _ _
  have fh : ∀ a : Over.mk y' ⟶ t'.G, fib a ≫ h = fib (ρ a) := fun a => pullback.hom_ext
    (by rw [Category.assoc, ← hp, ← Category.assoc, f₁]; exact (pullback.lift_fst _ _ _).symm)
    (by rw [Category.assoc, sq.isoPullback_hom_snd]
        exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)
  choose τ hτ hτw using fun v => exists_frm hw.1 hL hL' (x v).left (Θ.τ v) (by rw [hxl]; exact Θ.frm v)
  choose sig hsig using fun j i => ConstFam.exists_secThrough (K := Fin 1) (φ' := fun _ => pullback.fst t'.G.hom y')
    hw.1 hL hL' (fun _ => hp) (Θ.sig j i)
  have hv : ∀ {n : ℕ} {a : SecP t'.PP.L (pullback.fst t'.G.hom y') n} {b : SecP t.PP.L (pullback.fst t.G.hom (y' ≫ f)) n},
      TransportedAlt w a b h → ∀ v c, HasVal a (fib (x v)) (τ v) c ↔ HasVal b (fib (Θ.x v)) (Θ.τ v) c := fun T v c => by
    rw [← hx v, ← fh]
    exact T.hasVal_iff hL hL' hp _ (by rw [f₁]; exact hτw v) c
  have add : ∀ v v', x (v + v') = x v * x v' := fun v v' => inj (by rw [map_mul, hx, hx, hx, Θ.add])
  have x0 : (x 0).left = y' ≫ eSec t'.G := by
    have : x 0 = 1 := by
      have e := add 0 0
      rw [add_zero] at e
      exact left_eq_mul.1 e
    rw [this]
    show (toUnit _ ≫ η[t'.G]).left = _
    simp [eSec]
  refine ⟨⟨x, add, fun e v => inj ?_, τ, hτ, fun k hk => ?_, sig, fun n hn i v => (hv (hsig n i) v _).2 (Θ.val n hn i v),
    fun n hn s => ?_, fun n hn s hs => ?_⟩, fun v => ⟨hxl v, fun j k hjk => ?_⟩, fun k ψ p p' hpp ⟨l₁, l₂, l₃⟩ => ?_⟩
  · refine Over.OverMorphism.ext ?_
    rw [hx, Θ.lin, ρl, Over.comp_left, Over.comp_left, Category.assoc, m.act, ← Category.assoc, hxl]
  · obtain ⟨j, hj⟩ := exists_chart_pt hL ((x 0).left ≫ m.φ)
    refine (isUnit_wv w _ hj hk).mul_left_cancel ?_
    rw [← hτw 0 j k hj hk, Θ.rig j (by rw [← hxl]; exact hj)]
    have P := (maps_iff w _ (fun _ => eSec t.G) _ t'.PP.rig t.PP.rig m.cm.e _
      (rigPull_le m.cm.F m.cm.e m.cm.e_comm t.PP.L) (fun _ => rfl)).1 hw.2
    rw [x0] at hj hk ⊢
    have e := P _ y' (cpt F) (fun _ => j) (fun _ => k) (fun _ => hj trivial) (fun _ => hk trivial)
    rw [Fintype.prod_unique, zpow_one, m.base] at e
    have hj' : ⊤ ≤ ((y' ≫ f) ≫ eSec t.G) ⁻¹ᵁ t.PP.L.U j := by
      have := m.cm.e_comm
      rw [m.base] at this
      rw [Category.assoc, ← this, ← Category.assoc]; exact hj
    apply toStkA_injective
    rw [map_mul, toStkA_wv w _ hj hk]
    refine (toStkA_valR (y' ≫ f) _ _ (fun _ hz => mem_pull.2 (hj' hz)) _).trans ((congrArg Units.val e).trans ?_)
    rw [Units.val_mul]
    exact congrArg _ (toStkA_valR y' _ _ (fun _ hz => mem_pull.2 (hk hz)) _).symm
  · obtain ⟨b, hb⟩ := exists_thr_up hw.1 hL hL' hp s
    obtain ⟨N, r, i, hi⟩ := Θ.span n hn b
    exact ⟨N, r, i, fun v => (hv hb v _).2 (hi v)⟩
  · obtain ⟨b, hb⟩ := exists_thr_up hw.1 hL hL' hp s
    exact hb.eq_zero hL hp (Θ.sep n hn b fun v => (hv hb v _).1 (hs v))
  · exact hτw v j k ((le_div_iff _ j k).1 hjk).1 ((le_div_iff _ j k).1 hjk).2
  · obtain rfl : ρ p' = p := Over.OverMorphism.ext hpp
    refine ⟨inj (by rw [map_pow, l₁, map_one]), l₂, fun i i' z j' hj' => ?_⟩
    obtain ⟨j, hj⟩ := exists_chart_pt hL ((x z * p').left ≫ m.φ)
    have e := l₃ i i' z j (by rw [← hx, ← map_mul]; exact hj)
    have hj₁ : ⊤ ≤ ((fib (x z * p') ≫ pullback.fst t'.G.hom y') ≫ m.φ) ⁻¹ᵁ t.PP.L.U j := by rw [f₁]; exact hj
    have hj₂ : ⊤ ≤ (fib (x z * p') ≫ pullback.fst t'.G.hom y') ⁻¹ᵁ t'.PP.L.U j' := by rw [f₁]; exact hj'
    rw [← hx, ← map_mul, ← fh, TransportedAlt.sval_eq hp (hsig k i) _ hj₁ hj₂, TransportedAlt.sval_eq hp (hsig k i') _ hj₁ hj₂,
      _root_.mul_assoc, _root_.mul_assoc] at e
    exact ((isUnit_wv w _ hj₁ hj₂).pow k).mul_left_cancel e
end GlobalTheory.FibrePull
