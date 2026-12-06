-- Prove2me | solution 1 for GlobalTheory.Poinc.Tors.ValPair.exists_sumF
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:39:36.900234+00:00
-- url     : https://prove2.me/submissions/e71ea1ce-d524-4664-ba46-cd7b946d50ed

import Mathlib
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
import Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfFiniteOrderAny
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionValueAtTorsionPointEqSumTerms
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_0c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumIOfFinite
import Definitions.hex_8f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpandsFScale
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaTableAlgClosedCompleteSingleValued
import Definitions.hex_d5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueEqAdicSumAtImageOfZeroPair
import Theorems.hex_2b.hex_cf.Thm_GlobalTheory_AdicSum_sumF_calculus
import Theorems.hex_0f.hex_6d.Thm_GlobalTheory_InducedTranslation_eq_pow_of_rel
import Theorems.hex_26.hex_5f.Thm_GlobalTheory_IntEnd_exists_nsmul_and_neg
import Theorems.hex_b3.hex_30.Thm_GlobalTheory_NormTheta_exists_normalised
import Theorems.hex_6f.hex_2b.Thm_GlobalTheory_OneBasis_exists_valAt
import Theorems.hex_59.hex_aa.Thm_GlobalTheory_Poinc_Tors_ValPair_sumF_smul
import Theorems.hex_73.hex_6f.Thm_GlobalTheory_Poinc_Tors_ValPair_value_at_level
import Theorems.hex_0e.hex_1b.Thm_GlobalTheory_Poinc_Tors_coef_twistPull
import Theorems.hex_c6.hex_bf.Thm_GlobalTheory_TorsionAnyChar_existsAut_any
import Theorems.hex_89.hex_84.Thm_GlobalTheory_TorsionAnyChar_exists_odd_prime_ne_zero
import Theorems.hex_a1.hex_ab.Thm_GlobalTheory_TorsionAnyChar_exists_pow_eq_translT_any
import Theorems.hex_90.hex_6a.Thm_GlobalTheory_TorsionAnyChar_expBijF_any
import Theorems.hex_84.hex_5c.Thm_GlobalTheory_TorsionAnyChar_gtOnto_any
import Theorems.hex_80.hex_c3.Thm_GlobalTheory_TorsionAnyChar_indAtComp_any
import Theorems.hex_5a.hex_9f.Thm_GlobalTheory_TorsionAnyChar_indAtTransl_any
import Theorems.hex_0d.hex_15.Thm_GlobalTheory_TorusExt_isIota_iff_eq
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_d9.hex_78.Thm_GlobalTheory_UT_CoefBasic_coef_basic
import Theorems.hex_53.hex_2f.Thm_GlobalTheory_UT_CoefBasic_exists_gen_pt
import Theorems.hex_39.hex_6e.Thm_GlobalTheory_UT_CoefBasic_exists_pt
import Theorems.hex_00.hex_f2.Thm_GlobalTheory_UT_CoefBasic_pt_eq
import Theorems.hex_46.hex_b8.Thm_GlobalTheory_UT_TorsionValue_exists_frm_kap
import Theorems.hex_c0.hex_af.Thm_GlobalTheory_UT_exists_gen_mulPull_pow_unif
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_VVRank_exists_isTwistPull
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
namespace GlobalTheory.TorsionAnyChar
section
open GlobalTheory.InducedTranslation
theorem existsTransl_any :
    LL → AnyUF fun {R} _ _ {I} {D} {A} {G} _ _ U F _ _ => ∀ (k : ℕ), 1 ≤ k → ∀ p : QkPt D.toPre F k, ∃ x : TFK (R := R) F ⟶ A.A, ∀ (n N : ℕ), 1 ≤ n → N = k * n → ∀ q : QkPt D.toPre F N, q.y = n • p.y → q.g = p.g → IndAt U.toUnifPre F N q (translT A.A x) := by
  intro hL R _ _ I hR D A G _ _ hG U F _ _ _ k hk p
  obtain ⟨M, hMp, hM, hMF⟩ := exists_odd_prime_ne_zero F
  have hcard := (hL.1.mulN _ A M (by omega)).2.2.2.2 F (jFK (R := R) F) hMF
  have : Finite {x : Over.mk (jFK (R := R) F) ⟶ A.A // x ^ M = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  obtain ⟨m, hm4, hm⟩ : ∃ m, 4 ≤ m ∧
      Nat.card (Equiv.Perm {x : Over.mk (jFK (R := R) F) ⟶ A.A // x ^ M = 1}) ∣ m :=
    ⟨4 * _, Nat.le_mul_of_pos_right _ Nat.card_pos, Dvd.intro_left _ rfl⟩
  have hN : 4 ≤ k * m := hm4.trans (Nat.le_mul_of_pos_left _ hk)
  obtain ⟨g', hg'⟩ := (gtOnto_any hL R I hR D F).2.1 m (by omega) p.g
  obtain ⟨ψ, hψ⟩ := existsAut_any hL R I hR D A G hG U F k hk p
  obtain ⟨τ, q, h1, hord, e⟩ := eq_pow_of_rel D.tau_bimult p g' hg'
    (E := CategoryTheory.End (TFK (R := R) F ⊗ A.A)) (IndAt U.toUnifPre F (k * m))
    (fun a b c s t hs => by
      obtain ⟨c₁, c₂, c₃, c₄⟩ := indAtComp_any hL R I hR D A G hG U F (k * m) (by omega) a b c s t hs
      exact ⟨c₁, c₂, c₃ hN, c₄⟩)
    (fun q => by
      obtain ⟨χ, hχ⟩ := existsAut_any hL R I hR D A G hG U F (k * m) (by omega) q
      exact ⟨χ.hom, hχ 1 (k * m) le_rfl (_root_.mul_one _).symm q (one_nsmul _).symm rfl⟩)
    ψ.hom (hψ m _ (by omega) rfl)
  obtain ⟨x, hx⟩ := exists_pow_eq_translT_any hL A hMp hM hMF (jFK (R := R) F) τ h1.1 (by omega : 1 ≤ k * m) hord hm
  have e' : ψ.hom = translT A.A x := e.trans hx
  refine ⟨x, ?_⟩
  rw [← e']
  exact hψ
end
end GlobalTheory.TorsionAnyChar
end
end
section
noncomputable section
namespace GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable (hB : D.TauBimult) {k : ℕ}
end GlobalTheory.TorusExt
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Tors GlobalTheory.Poinc.Tors.ValPair
open GlobalTheory.UT.CoefBasic GlobalTheory.AdicSum
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {F : Type} [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F]
attribute [local instance] TorusExt.gtGroup
theorem solution (hB : AdmBase R I) (hG : IsSemiAbelian G) (U : Unif I D A G)
    {w₀ ρ} (hN : NormW U.toUnifPre w₀ ρ) {n : ℕ} (hn : 1 ≤ n) (p : QkPt D.toPre F n) (hp : p.y = 0) {k : ℕ}
    (hk : 1 ≤ k) (W : Frm D.toPre F k p.g.b) (hW : W.IsGen) (t : SecA A F k) (s : Fam D.toPre F k)
    (hs : U.ExpandsF F k w₀ t s) : ∃ r, SumF I F (coef s p.g W) r := by
  have hL := GlobalTheory.firstFiveLaws
  have hpos : 1 ≤ k * n ^ 2 := Nat.mul_pos hk (Nat.pow_pos hn)
  obtain ⟨h, hh⟩ := (GlobalTheory.TorsionAnyChar.gtOnto_any hL R I hB D F).2.1 n hn p.g
  let q : QkPt D.toPre F (k * n ^ 2) := TorusExt.qkMk D.tau_bimult 0 h (by
    rw [show k * n ^ 2 = n * n * k by ring, mul_nsmul, mul_nsmul, ← (TorusExt.isNsmul_iff_eq _ _ _).1 hh,
      TorusExt.qk_nsmul D.tau_bimult p, hp, map_zero, smul_zero])
  obtain ⟨x, hx⟩ := GlobalTheory.TorsionAnyChar.existsTransl_any hL R I hB D A G hG U F _ hpos q
  have hx' := (GlobalTheory.TorsionAnyChar.indAtTransl_any hL R I hB D A G hG U F _ hpos q x).1
    (hx 1 _ le_rfl (Nat.mul_one _).symm q (one_nsmul _).symm rfl)
  obtain ⟨E, eG, eA, eB, eh, eAct⟩ := (GlobalTheory.IntEnd.exists_nsmul_and_neg hL R _ hB D A G hG U).1 n
  have hinj : Function.Injective E.h := fun a b h => by
    rw [eh, eh, ← natCast_zsmul, ← natCast_zsmul] at h
    exact smul_right_injective _ (by exact_mod_cast (by omega : n ≠ 0)) h
  obtain ⟨⟨κ, hκ⟩, hpull⟩ := coef_twistPull hL R _ hB D A G hG U F E hinj (k * n ^ 2) k hk hpos
    (by rw [eG]; exact exists_gen_mulPull_pow_unif R _ D A G U.toUnifPre n k _ rfl)
  have hAct : E.Act h p.g := (eAct F _ _).2 hh
  obtain ⟨α₀, hα₀⟩ := hL.1.mulPull _ A n
  have e₁ : (snd (TFK (R := R) F) A.A).left ≫ (mulA A.A n).left = (snd (TFK (R := R) F) A.A ^ n).left := by
    rw [← Over.comp_left, MonObj.comp_pow, Category.comp_id]
  obtain ⟨α₁, hα₁, -⟩ := exists_gen A.isLB
    (φ' := ![(snd (TFK (R := R) F) A.A).left, (snd (TFK (R := R) F) A.A ^ n).left])
    (ε' := ![((k * n ^ 2 : ℕ) : ℤ), -(k : ℤ)])
    (fun U _ f => by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Category.comp_id, e₁]
      congr 2 <;> push_cast <;> ring)
    (GeneratorPullback.powGen A.L _ _ (LB.pullGen A.L _ _ α₀ (snd (TFK (R := R) F) A.A).left) k)
    (powGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ hα₀ _) k)
  obtain ⟨α, hα, hαn⟩ := GlobalTheory.NormTheta.exists_normalised A.isLB hN.2.1 n _ _ _ rfl α₁ hα₁
  obtain ⟨t', ht'⟩ := GlobalTheory.VVRank.exists_isTwistPull A.A (ψ := mulT A.A _ n) (hm := lift_snd _ _) A.isLB hα t
  obtain ⟨s', hs', -⟩ := ((GlobalTheory.TorsionAnyChar.expBijF_any hL R _ hB D A G hG U).1 F _ hpos w₀ hN.1).1 t'
  obtain ⟨W', hW'⟩ := (coef_basic R D.toPre F (k * n ^ 2) h).1
  obtain ⟨w, hw, hwv⟩ := TorsionValue.exists_frm_kap hAct.1 W' hW' κ hκ.1
  obtain ⟨h₁, h₂⟩ := hpull w₀ ρ hN (mulT A.A _ n) (snd _ A.A ^ n) (lift_snd _ _) (lift_fst _ _)
    (by rw [eA, MonObj.comp_pow, Category.comp_id]) α hα hαn t t' s s' hs hs' ht' κ hκ h p.g hAct W' w hW' hw hwv
  obtain ⟨z₀⟩ := exists_pt (R := R) (F := F)
  obtain ⟨e, he⟩ : ∃ e : FrAt x, e.IsGen := exists_gen_pt A.isLB z₀ (fun y => pt_eq y z₀) _ _
  obtain ⟨c, hc⟩ := GlobalTheory.OneBasis.exists_valAt A F hL.1 t' x he
  obtain ⟨l, -, H⟩ := value_at_level hB hG U hN hpos q x hx' e he W' hW'
  have S := ((sumF_calculus R I hB F _ _ (fun _ => 0) _ 0).2.2 _ E.h hinj h₂).2 (H t' s' c hs' hc)
  obtain ⟨d, -, -, hdc⟩ := ((coef_basic R D.toPre F k p.g).2.2 w hw).2.2.1 W hW
  have S' := sumF_smul hB d S
  simp only [Function.comp_apply, h₁, ← hdc] at S'
  exact ⟨_, S'⟩
