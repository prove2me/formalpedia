-- Prove2me | solution 1 for GlobalTheory.SiegelPower.exists_tObj_isSharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:27:11.386434+00:00
-- url     : https://prove2.me/submissions/b38e86b1-a9be-498b-ade0-e9079084a22f

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_2c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxesStatement
import Definitions.hex_38.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDefStatement
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_02.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectEighthPowerPrincipalSiegel
import Theorems.hex_53.hex_24.Thm_GlobalTheory_SiegelPower_pow_eq_prod
import Theorems.hex_1f.hex_ab.Thm_GlobalTheory_SiegelPower_pow_eq_one_of_weilIs
import Theorems.hex_8a.hex_bc.Thm_GlobalTheory_SiegelPower_eq_one_of_geometric
import Theorems.hex_93.hex_17.Thm_GlobalTheory_SiegelPower_smoothOfRelativeDimension_of_card
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_SiegelPower_prod_zpow_eq
import Theorems.hex_88.hex_09.Thm_GlobalTheory_SiegelPower_existsUnique_coord
import Theorems.hex_67.hex_25.Thm_GlobalTheory_SiegelPower_sum_omega
import Theorems.hex_97.hex_71.Thm_GlobalTheory_SiegelPower_pull_bi
import Theorems.hex_01.hex_30.Thm_GlobalTheory_SiegelPower_rigidified_sharp
import Theorems.hex_9d.hex_a1.Thm_GlobalTheory_SiegelPower_sym_sharp
import Theorems.hex_d9.hex_5f.Thm_GlobalTheory_SiegelPower_exists_theta_sharp
import Theorems.hex_05.hex_16.Thm_GlobalTheory_SiegelPower_kTriv_sharp
import Theorems.hex_7a.hex_ae.Thm_GlobalTheory_SiegelPower_two_smul_sharp
import Theorems.hex_0c.hex_9b.Thm_GlobalTheory_SiegelPower_unitS_pull
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_d8.hex_70.Thm_GlobalTheory_Cartier_SecMaps_on
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_85.hex_4c.Thm_GlobalTheory_CommutatorPairing_exists_weilIs
import Theorems.hex_37.hex_6e.Thm_GlobalTheory_DescendedPrincipal_pow_eq_one_of_weilIs
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_ab.hex_8f.Thm_GlobalTheory_T_biadditive_of_trivial_on_axes
import Theorems.hex_f2.hex_00.Thm_GlobalTheory_T_relAmple_formBundle_power_of_posDef
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d5.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_powObj
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SiegelPower
open GlobalTheory.CechPic
namespace GlobalTheory.SiegelPower
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (h g : ℕ) (W : Matrix (Fin 8) (Fin 8) ℤ) (J : Type) (a : J → Matrix (Fin 8) (Fin 8) ℤ) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] (Fin 8 → (Fin h ⊕ Fin h → ℤ))), IsE8 W → IsSharpBasis W bas → ∀ (k : ℕ) (o : Type) [CommRing o] (b : TBase o k) (S : Scheme.{0}) (s : S ⟶ Sp o) (c : SiegPre h k (b.ζ : o) s), Odd k → 3 ≤ k → b.ζ ^ k = 1 → c.Principal → ∃ t : TObj g k J b s, IsSharp W a bas t c := by
  intro hL _ h g W J a bas hW hbas k o _ b S s c hk h3 hζ hc
  have hG := hL.globalFns
  have hk0 : k ≠ 0 := by omega
  haveI : NeZero k := ⟨hk0⟩
  obtain ⟨G, _, pr, hab, hpr, hu⟩ : ∃ (G : Over S) (_ : GrpObj G) (pr : Fin 8 → (G ⟶ c.A)), IsAbelianScheme G ∧
      (∀ u, IsMonHom (pr u)) ∧ ∀ (T : Over S) (y : Fin 8 → (T ⟶ c.A)), ∃! x : T ⟶ G, ∀ u, x ≫ pr u = y u :=
    ⟨Out.powObj c.A 8, inferInstance, Out.powPr c.A, AbelianSchemeGerms.isAbelianScheme_powObj c.A c.ab 7, fun u => inferInstance,
      fun T y => ⟨(Out.powIsLimit c.A 8).lift (Fan.mk T y), fun u => (Out.powIsLimit c.A 8).fac (Fan.mk T y) ⟨u⟩,
        fun x hx => (Out.powIsLimit c.A 8).uniq (Fan.mk T y) x fun u => hx u.as⟩⟩
  have := hab.comm
  have hP := c.isLB
  have hD : c.diag.IsLB := pull_isLB hP _
  have hB : ∀ (T : Over S) (x x' y : T ⟶ c.A), bi hP (x * x') y = bi hP x y + bi hP x' y := fun T x x' y => by
    have e := (cls_eq_zero_iff (LB.isLB_linComb hP _ _)).2
      (GlobalTheory.T.biadditive_of_trivial_on_axes hG S c.A c.diag c.ab hD hc.1 c.P hP c.rig₁ c.rig₂ T x x' y).1
    rw [cls_linComb hP, Fin.sum_univ_three] at e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, neg_smul] at e
    rw [← sub_eq_zero, ← e]
    simp only [bi]
    abel
  have hs : ∀ (T : Over S) (x y : T ⟶ c.A), bi hP x y = bi hP y x := fun T x y => by
    have e : cls c.P hP = bi hP (snd c.A c.A) (fst c.A c.A) := (cls_eq_iff hP (pull_isLB hP _)).2 c.symm
    rw [bi, e, pull_bi, lift_fst, lift_snd]
  have hLB : (sharp c.P pr W).IsLB := LB.isLB_linComb hP _ _
  have rigid := rigidified_sharp hP pr W hpr hB
  have sym := sym_sharp hP pr W hpr hB hs
  have ample : Out.RelAmple G (sharp c.P pr W) := GlobalTheory.T.relAmple_formBundle_power_of_posDef hG h k 8 o b.ζ S s c G pr W hpr hu hc.1 hW.1
  have ktriv := kTriv_sharp hP pr W hpr hB hs hu hW.2 hc.2
  have ext : ∀ {T : Over S} {x y : T ⟶ G}, (∀ u, x ≫ pr u = y ≫ pr u) → x = y := fun {T x y} e =>
    (hu T fun u => y ≫ pr u).unique e fun _ => rfl
  choose act hact using fun j => (hu G fun u => (List.ofFn fun v => pr v ^ a j u v).prod).exists
  choose pt hpt using fun i => (hu (Out.baseOver S) fun u => toUnit _ ≫ c.lev (bas (Pi.single i 1) u)).exists
  have hact' : ∀ j, IsMonHom (act j) := fun j => hL.rigidity S G G hab hab _ (ext fun u => by
    have e : ∀ v, η[G] ≫ pr v = 1 := fun v => by simp [Hom.one_def]
    rw [Category.assoc, hact, e, List.prod_ofFn]
    refine (map_prod (preHom (G := c.A) η[G]) _ _).trans (Finset.prod_eq_one fun v _ => ?_)
    rw [map_zpow]
    exact (congrArg (· ^ a j u v) (e v)).trans (one_zpow _))
  have tor : ∀ i, pt i ^ k = 1 := fun i => ext fun u => by
    rw [MonObj.pow_comp, hpt, ← MonObj.comp_pow, c.lev_tors, MonObj.comp_one, MonObj.one_comp]
  have hpt' : ∀ {T : Over S} (r : T ⟶ Out.baseOver S) i u,
      (r ≫ pt i) ≫ pr u = toUnit T ≫ c.lev (bas (Pi.single i 1) u) := fun r i u => by
    rw [Category.assoc, hpt, comp_toUnit_assoc]
  have lin : ∀ {T : Over S} (p : Fin (2 * g) → (T ⟶ G)) (m : Fin (2 * g) → ℕ) u,
      Out.linComb p m ≫ pr u = ∏ i, (p i ≫ pr u) ^ m i := fun {T} p m u => by
    let F : (T ⟶ G) →* (T ⟶ c.A) := MonoidHom.mk' (· ≫ pr u) fun x y => MonObj.mul_comp x y _
    rw [Out.linComb, List.prod_ofFn]
    exact (map_prod F _ _).trans (Finset.prod_congr rfl fun i _ => map_pow F _ _)
  have geo : ∀ (K : Type) [Field K] (x : Sp K ⟶ S), ∃ β : o →+* K, x ≫ s = spMap β ∧ (k : K) ≠ 0 := fun K _ x =>
    ⟨(Spec.preimage (x ≫ s)).hom, (Spec.map_preimage _).symm, by
      simpa using (b.unit.map (Spec.preimage (x ≫ s)).hom).ne_zero⟩
  have bij : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ S) (y : Over.mk x ⟶ G), y ^ k = 1 →
      ∃! cc : Ix g k, Out.linComb (fun i => (Over.homMk x (by simp) : Over.mk x ⟶ Out.baseOver S) ≫ pt i)
        (fun i => (cc i).val) = y := fun K _ _ x y hy => by
    obtain ⟨β, hβ, -⟩ := geo K x
    obtain ⟨g₁, g₂, -⟩ := c.geom K x β (Units.map β.toMonoidHom b.ζ) hβ rfl
    refine (existsUnique_congr fun cc => ?_).1 (existsUnique_coord hk0 (fun e => toUnit (Over.mk x) ≫ c.lev e)
      (fun e e' => by rw [c.lev_add, MonObj.comp_mul]) g₁ g₂ bas (fun u => y ≫ pr u)
      fun u => by rw [← MonObj.pow_comp, hy, MonObj.one_comp])
    refine ⟨fun H => ext fun u => ?_, fun H u => ?_⟩
    · rw [lin, ← H u]
      simp only [hpt']
    · rw [← H, lin]
      simp only [hpt']
  have dim : SmoothOfRelativeDimension g G.hom := by
    refine smoothOfRelativeDimension_of_card hL.mulN G hab hLB rigid sym ample ktriv (n := k) (by omega)
      fun K _ _ x => ⟨(geo K x).choose_spec.2, ?_⟩
    let F : Ix g k → {y : Over.mk x ⟶ G // y ^ k = 1} := fun cc =>
      ⟨Out.linComb (fun i => (Over.homMk x (by simp) : Over.mk x ⟶ Out.baseOver S) ≫ pt i) (fun i => (cc i).val), by
        rw [Out.linComb, List.prod_ofFn, ← Finset.prod_pow]
        refine Finset.prod_eq_one fun i _ => ?_
        rw [← pow_mul, mul_comm, pow_mul, ← MonObj.comp_pow, tor, MonObj.comp_one, one_pow]⟩
    have hF : Function.Bijective F := (Function.bijective_iff_existsUnique F).2 fun y =>
      (existsUnique_congr fun cc => Subtype.ext_iff.symm).1 (bij K x y.1 y.2)
    rw [← Nat.card_eq_of_bijective F hF, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  let P : Out.PolAV S :=
    { A := G, isAb := hab, g := g, smoothDim := dim, L := sharp c.P pr W, isLB := hLB, rigid := rigid, sym := sym
      ample := ample, ktriv := ktriv }
  have pairing : ∀ i j, Out.WeilIs G (sharp c.P pr W) k (pt i) (pt j) (unitS s b.ζ ^ Out.stdSymp g i j) := by
    intro i j
    have th : ∀ i (p : (Out.baseOver S).left), ∃ V : (Out.baseOver S).left.Opens, p ∈ V ∧
        ∃ θ : Out.ThetaGrp G (sharp c.P pr W) k (Out.overRes V), θ.pt = Out.overResι V ≫ pt i := fun i p =>
      ⟨⊤, trivial, exists_theta_sharp hP pr W hpr hB hs _ (by rw [← MonObj.comp_pow, tor, MonObj.comp_one])⟩
    obtain ⟨d, hd⟩ := CommutatorPairing.exists_weilIs hG hab hLB (th i) (th j)
    have h₁ : d ^ k = 1 := pow_eq_one_of_weilIs hG P k (tor i) hd
    have h₂ : unitS s b.ζ ^ k = 1 := by
      unfold unitS unitOn
      rw [← map_pow, ← map_pow, hζ, map_one, map_one]
    let e : Γ(S, ⊤)ˣ := unitS s b.ζ ^ Out.stdSymp g i j
    let d' : Γ(S, ⊤)ˣ := d
    have h₁' : d' ^ k = 1 := h₁
    have h₃ : (d' * e⁻¹) ^ k = 1 := by
      rw [mul_pow, h₁', inv_pow, ← zpow_natCast, ← zpow_mul, mul_comm _ (k : ℤ), zpow_mul, zpow_natCast, h₂, one_zpow,
        inv_one, _root_.mul_one]
    have h₄ : (d' * e⁻¹).val = 1 := by
      refine eq_one_of_geometric hk _ (by rw [← Units.val_pow_eq_pow_val, h₃, Units.val_one]) fun K _ _ x => ?_
      obtain ⟨β, hβ, hK⟩ := geo K x
      refine ⟨hK, ?_⟩
      let z : Kˣ := Units.map β.toMonoidHom b.ζ
      obtain ⟨-, -, g₃⟩ := c.geom K x β z hβ rfl
      let r : Over.mk x ⟶ Out.baseOver S := Over.homMk x (by simp)
      let φ : Γ(S, ⊤)ˣ →* Γ(Sp K, ⊤)ˣ := Units.map x.appTop.hom.toMonoidHom
      have w : Out.WeilIs G (sharp c.P pr W) k (r ≫ pt i) (r ≫ pt j) (φ d') :=
        CommPairing.weilIs_pull hG hab hLB r hd
      have lv : ∀ i (q : (Fin 8 × Fin 8) × Fin 3), (r ≫ pt i) ≫ ![pr q.1.1 * pr q.1.2, pr q.1.1, pr q.1.2] q.2 =
          toUnit _ ≫ c.lev (![bas (Pi.single i 1) q.1.1 + bas (Pi.single i 1) q.1.2, bas (Pi.single i 1) q.1.1,
            bas (Pi.single i 1) q.1.2] q.2) := by
        rintro i ⟨uv, l⟩
        fin_cases l
        · show (r ≫ pt i) ≫ (_ * _) = toUnit _ ≫ c.lev (_ + _)
          rw [MonObj.comp_mul, hpt', hpt', c.lev_add, MonObj.comp_mul]
        · exact hpt' r i _
        · exact hpt' r i _
      have w₂ := pow_eq_prod hG hab hLB hD
        (fun q : (Fin 8 × Fin 8) × Fin 3 => ![pr q.1.1 * pr q.1.2, pr q.1.1, pr q.1.2] q.2)
        (by
          rintro ⟨uv, l⟩
          fin_cases l
          · exact inferInstanceAs (IsMonHom (lift (pr uv.1) (pr uv.2) ≫ μ[c.A]))
          · exact hpr _
          · exact hpr _) _ 2 (two_smul_sharp hP pr W hB hs hLB) w
        (fun q => by rw [lv, lv]; exact g₃ _ _)
      have hz : φ (unitS s b.ζ) = unitOn z := unitS_pull x s β hβ b.ζ
      have on : ∀ m : ℤ, unitOn (z ^ m) = unitOn z ^ m := fun m => map_zpow _ _ _
      have w₃ : φ d' ^ (2 : ℤ) = φ e ^ (2 : ℤ) := by
        refine w₂.trans ?_
        rw [map_zpow, hz, ← zpow_mul, ← hbas i j, ← sum_omega]
        refine Eq.trans (Finset.prod_congr rfl fun q _ => ?_) (prod_zpow_eq (unitOn z) _)
        exact (congrArg (· ^ _) (on _)).trans (zpow_mul _ _ _).symm
      have w₄ : φ (d' * e⁻¹) ^ 2 = 1 := by
        rw [map_mul, map_inv, ← zpow_natCast, mul_zpow, inv_zpow]
        exact mul_inv_eq_one.2 w₃
      exact congrArg Units.val w₄
    have h₅ : d' = e := mul_inv_eq_one.1 (Units.ext h₄)
    exact (congrArg (Out.WeilIs G (sharp c.P pr W) k (pt i) (pt j)) h₅).mp hd
  exact ⟨{ A := G, ab := hab, dim := dim, L := sharp c.P pr W, isLB := hLB, rigid := rigid, sym := sym, ample := ample
           ktriv := ktriv, pt := pt, torsion := tor, bij := bij, pairing := pairing, act := act, hom := hact' },
    pr, hpr, hu, PolBaseChange.lbIso_refl hLB, hact, fun i u => by
      refine (congrArg (fun q => q.left) (hpt i u)).trans ?_
      exact Category.id_comp _⟩
end GlobalTheory.SiegelPower
