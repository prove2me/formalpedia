-- Prove2me | solution 1 for GlobalTheory.cmPoint
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:03:21.486833+00:00
-- url     : https://prove2.me/submissions/ba6a6388-2887-46a3-9bbb-ac1a86852c72

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_c3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFgForallOverLbIso
import Theorems.hex_b6.hex_e4.Thm_GlobalTheory_LieCombBaseChange_dualMap_over
import Theorems.hex_08.hex_52.Thm_GlobalTheory_PureType_IsHomFamily_descend
import Theorems.hex_35.hex_c0.Thm_GlobalTheory_PureType_dualMapR_comp
import Theorems.hex_9b.hex_6e.Thm_GlobalTheory_PureType_exists_tangent_over
import Theorems.hex_70.hex_1d.Thm_GlobalTheory_Spread_exists_fg_forall_over_lbIso
import Theorems.hex_51.hex_81.Thm_GlobalTheory_Spread_exists_fg_points
import Theorems.hex_e4.hex_2b.Thm_GlobalTheory_Spread_lbIso_pow_pull_comp
import Theorems.hex_3b.hex_03.Thm_GlobalTheory_cmPoint_complex
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_97.hex_b0.Thm_GlobalTheory_lbIso_lbPow_pull
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_69.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubCancel
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_d9.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabCancel
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory
open PureType
theorem solution (hT : ThetaUnifAV) (hW : Out.WeilSt) : CMPoint := by
  intro E _ _ _ H D l Xo g ty FU i Pe hP k hk _ P₀ v₀ _ hv₀ PC ψ u₀ c hg hψ hL hu hc hΛ S hS R₀ hR₀
  obtain ⟨y', t', m', v', φ', hy', hyu, -, hv', hφ'⟩ :=
    cmPoint_complex hT hW E H D l Xo g ty FU i Pe hP k hk P₀ v₀ hv₀ PC ψ u₀ c hg hψ hL hu hc hΛ
  have hid : spMap (AlgHom.id k ℂ).toRingHom = 𝟙 _ := Spec.map_id _
  have := Xo.smooth
  have : Smooth Xo.s := SmoothOfRelativeDimension.smooth D.dim _
  have := Xo.univ.t.semi.smooth
  have := P₀.isAb.proper
  have := P₀.isAb.smooth

  obtain ⟨R₁, y₁, h₁, le₁, hy₁⟩ := Spread.exists_fg_points
    (pullback.snd Xo.s (spMap (IntermediateField.inclusion hk).toRingHom))
    (fun _ : Unit => pullback.lift y' (spMap (algebraMap k ℂ)) (hy'.trans (spMap_comp_ring _ _).symm))
    (fun _ => pullback.lift_snd _ _ _) R₀ hR₀
  have e₁ : spMap R₁.val.toRingHom ≫ y₁ () ≫ pullback.fst _ _ = y' := by
    rw [← Category.assoc, (hy₁ ()).2, pullback.lift_fst]

  have gen : ∀ ε : ℤˣ, ∃ T : Set (lat hP (((ε : ℤ) : ℂ) * H.rt0)), AddSubgroup.closure T = ⊤ ∧ T.Finite := fun ε => by
    have := (FU.Di i).fin
    have : Module.Finite ℤ (lat hP (((ε : ℤ) : ℂ) * H.rt0)) := Module.Finite.trans (𝓞 E) _
    exact AddGroup.fg_iff.1 (Module.Finite.iff_addGroup_fg.1 this)
  choose T hT hTf using gen
  have : ∀ ε, Finite ↥(S ε ∪ T ε) := fun ε => ((hS ε).union (hTf ε)).to_subtype
  choose N hN hI using fun ε a => (hφ' ε).1.2.2.2.2 a trivial
  have hL' : LBIso t'.PP.L (Xo.univ.t.PP.L.pull m'.φ) := m'.lin.imp fun _ h => h.1
  have hP := Xo.univ.t.PP.isLB
  obtain ⟨R, le, hR, hψ⟩ := Spread.exists_fg_forall_over_lbIso P₀.A.hom Xo.univ.t.G.hom h₁ (y₁ () ≫ pullback.fst _ _)
    (J := Σ ε : ℤˣ, ↥(S ε ∪ T ε)) (fun a => (φ' a.1 a.2).left ≫ m'.φ)
    (fun a => by rw [e₁, Category.assoc, m'.cart.1.w, ← Category.assoc, Over.w]; rfl)
    (fun a => isLB_lbPow hP (N a.1 a.2)) (fun a => isLB_lbPow P₀.isLB _)
    (fun a => LBIso.trans (pull_isLB (isLB_lbPow hP _) _) (isLB_lbPow (pull_isLB t'.PP.isLB _) _)
      (pull_isLB (isLB_lbPow P₀.isLB _) _) (Spread.lbIso_pow_pull_comp hP t'.PP.isLB hL' _ rfl _).symm
      (LBIso.trans (isLB_lbPow (pull_isLB t'.PP.isLB _) _) (isLB_lbPow (pull_isLB P₀.isLB _) _)
        (pull_isLB (isLB_lbPow P₀.isLB _) _) (hI a.1 a.2) (lbIso_lbPow_pull P₀.isLB _ _)))
  set y : Sp R ⟶ Xo.X := spMap (Subalgebra.inclusion le).toRingHom ≫ y₁ () ≫ pullback.fst _ _ with hy
  have e₂ : spMap R.val.toRingHom ≫ y = y' := by
    rw [hy, ← Category.assoc, spMap_comp_ring]
    exact e₁
  obtain ⟨t, m, -⟩ : ∃ (t : SAB H (Sp R)) (m : SABMap t Xo.univ.t y), True := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull Out.CubePf.cubePull y Xo.univ.t
    exact ⟨_, m, trivial⟩
  subst e₂
  obtain ⟨n, hn⟩ := sabCancel pullCubCancel E H _ _ _ _ _ _ _ _ m m'
  have hn' : m'.φ = n.φ ≫ m.φ := hn
  have hB := isGrpPullback_pullback P₀.A (spMap (algebraMap k R))
  have hβ : IsGrpPullback ((Over.pullback (spMap (algebraMap k ℂ))).obj P₀.A)
      ((Over.pullback (spMap (algebraMap k R))).obj P₀.A) (spMap R.val.toRingHom) (Spread.bcMap P₀.A.hom R.val) :=
    hB.cancel ((isGrpPullback_pullback P₀.A (spMap (algebraMap k ℂ))).congr (Spread.spMap_algHom_comp R.val).symm
      (Spread.bcMap_fst _ _).symm) (Spread.bcMap_snd _ _)
  obtain ⟨v, hv, hvv⟩ := exists_tangent_over _ hB hv₀
  have hvβ : v'.left ≫ Spread.bcMap P₀.A.hom R.val = spMap (Chart.dualMapR R.val.toRingHom) ≫ v.left := by
    apply pullback.hom_ext
    · rw [Category.assoc, Spread.bcMap_fst, hv', Category.assoc]
      erw [hvv]
      rw [← Category.assoc, spMap_comp_ring]
      congr 2
      exact (dualMapR_comp (algebraMap k R) R.val.toRingHom).symm
    · rw [Category.assoc, Spread.bcMap_snd, Category.assoc]
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w v'))).trans
        ((LieCombBaseChange.dualMap_over _).symm.trans (congrArg (_ ≫ ·) (Over.w v).symm))
  have : Flat ((Over.pullback (spMap (algebraMap k R))).obj P₀.A).hom :=
    inferInstanceAs (Flat (pullback.snd P₀.A.hom _))
  have hLm : LBIso t.PP.L (Xo.univ.t.PP.L.pull m.φ) := m.lin.imp fun _ h => h.1
  choose φ hφ hφ₁ using fun ε : ℤˣ => IsHomFamily.descend (f := R.val.toRingHom) Subtype.val_injective n.cart n.act hβ
    (M := P₀.L.pull (pullback.fst P₀.A.hom (spMap (algebraMap k R)))) hvβ
    (ρ := ((ε : ℤ) : R) * algebraMap k R (IntermediateField.inclusion hk (baseKA l).ρ)) (T := S ε ∪ T ε)
    (by rw [map_mul, map_intCast]; exact (hφ' ε).1)
    (top_le_iff.1 ((hT ε).ge.trans (AddSubgroup.closure_mono Set.subset_union_right))) Set.subset_union_left
    (fun a ha => by
      obtain ⟨χ, c₁, c₂, c₃⟩ := hψ ⟨ε, a, ha⟩
      have d₁ := m.cart.1.lift_fst χ _ c₁
      have d₂ := m.cart.1.lift_snd χ _ c₁
      refine ⟨Over.homMk (m.cart.1.lift χ _ c₁) d₂, m.cart.1.hom_ext ?_ ?_, N ε a, hN ε a, ?_⟩
      · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hn'.symm)).trans (c₂.symm.trans
          ((congrArg (_ ≫ ·) d₁.symm).trans (Category.assoc _ _ _).symm))
      · rw [Category.assoc, Category.assoc, n.cart.1.w, Over.w, ← Category.assoc, Over.w]
        exact (Spread.bcMap_snd _ _).symm
      · exact LBIso.trans (isLB_lbPow (pull_isLB t.PP.isLB _) _) (pull_isLB (isLB_lbPow hP _) _)
          (isLB_lbPow (pull_isLB P₀.isLB _) _) (Spread.lbIso_pow_pull_comp hP t.PP.isLB hLm _ d₁.symm _)
          (LBIso.trans (pull_isLB (isLB_lbPow hP _) _) (pull_isLB (isLB_lbPow P₀.isLB _) _)
            (isLB_lbPow (pull_isLB P₀.isLB _) _) c₃ (lbIso_lbPow_pull P₀.isLB _ _).symm))
  refine ⟨R, hR, le₁.trans le, y, t, m, v, φ, ?_, (Category.id_comp _).symm.trans (hid ▸ hyu), hv, hvv,
    fun ε => ⟨hφ₁ ε, fun a z x hx hx' => ?_⟩⟩
  · rw [hy, Category.assoc, Category.assoc, pullback.condition, reassoc_of% (hy₁ ()).1, spMap_comp_ring,
      spMap_comp_ring]
    rfl
  · let x' : Sp ℂ ⟶ pullback P₀.A.hom (spMap (algebraMap k ℂ)) := pullback.lift (x ≫ pullback.fst _ _) (𝟙 _) (by
      rw [Category.assoc, pullback.condition, reassoc_of% hx', Spread.spMap_algHom_comp, Category.id_comp])
    have e : x' ≫ Spread.bcMap P₀.A.hom R.val = x := by
      apply pullback.hom_ext
      · rw [Category.assoc, Spread.bcMap_fst, pullback.lift_fst]
      · rw [Category.assoc, Spread.bcMap_snd, pullback.lift_snd_assoc, Category.id_comp, hx']
    rw [← (hφ' ε).2 a z x' ((pullback.lift_fst _ _ _).trans hx) ((pullback.lift_snd _ _ _).trans hid.symm), ← e, hn',
      Category.assoc]
    exact congrArg (x' ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m.φ) (hφ ε a).symm).trans
      (Category.assoc _ _ _)))
