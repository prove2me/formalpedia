-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.noLin_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:12:42.086496+00:00
-- url     : https://prove2.me/submissions/921bd9a7-29cc-4560-9ad7-b82a6fcb7f13

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
import Definitions.hex_1c.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_MmOfUnitMul
import Theorems.hex_71.hex_c4.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_aLin_sum_right
import Theorems.hex_20.hex_9a.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_adj_seq
import Theorems.hex_67.hex_63.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_linAct_of_lim
import Theorems.hex_4d.hex_72.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_linAct_int
import Theorems.hex_f8.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_orth
import Theorems.hex_0d.hex_8e.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_onType
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_e1.hex_f4.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_wd
import Theorems.hex_82.hex_79.Thm_Formalism_L2_FormalSeriesBounds_InL_sum
import Theorems.hex_85.hex_13.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_sum
import Theorems.hex_a0.hex_cb.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLSmall_lSmall_holds
import Theorems.hex_e6.hex_19.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_pow_cong
import Theorems.hex_f1.hex_b9.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_star_rel
import Theorems.hex_f6.hex_b8.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_tends_pow_one
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_bc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_mm_add
import Theorems.hex_e1.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_mm_sum
import Theorems.hex_80.hex_3f.Thm_P2M_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_mul_ge__92a579d41512
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MaximalIdealCongruence RowTiePE0 RowTiePProj RowTiePLSmall SelfLinear
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hAdj : ALinAdjSt) (hPL : ProjLieSelfSt) {C : Type} [Field C] [CharZero C] {V : VF C}
    {O : Type} [CommRing O] [StarRing O] {dd : ℕ} (Y : FBChart C V O dd) {d : ℕ} [NeZero d] {I0 : Type} [Fintype I0]
    (p : SelfData Y d I0) (g : Fin 2) (a0 : ZMod d) (u0 : Fin dd → C) (hu0 : ∀ i, V.Ge 0 (u0 i))
    (heig : ∀ β, linAct (Y.B.A.act β) u0 = p.em a0 β • u0) (hV1 : Y.FirstVanishingAt u0)
    (hc0 : ∀ q : I0, V.MM (∑ col, Y.aLin (fun i => p.gm a0 col g * u0 i)
      (fun i => p.gm (p.ty0 q) col (1 - g) * p.e q i))) :
    ∀ v : Fin dd → C, (∀ i, V.Ge 0 (v i)) → V.MM (Y.aLin u0 v) := by
  intro v hv
  have hq : ∀ q, V.MM (Y.aLin u0 (p.e q)) := fun q => by
    by_cases h : a0 + 1 = p.ty0 q + p.hd
    · exact onType Y p g a0 u0 hu0 q h (hc0 q)
    · exact orth hAdj Y p a0 u0 hu0 heig hV1 q h
  obtain ⟨ε, hε, hε1, hεx⟩ := p.em_unr
  have hl2 : 2 ≤ V.l := V.l_prime.two_le
  have hεs := star_rel hε
  have hεs1 : ∀ a, V.MM (p.em a (star ε) - 1) := fun a => by rw [p.em_conj]; exact hε1 _
  have hεsx : ∀ x : O, (∀ a, V.MM (p.em a x)) → ∃ y, star ε * x = (V.l : O) * y := by
    intro x hx
    obtain ⟨y, hy⟩ := hεx (star x) fun a => by rw [p.em_conj]; exact hx _
    refine ⟨star y, ?_⟩
    have h := congrArg star hy
    simp only [star_mul, star_star, star_natCast] at h
    rw [mul_comm, h, mul_comm]
  have cvA : ActCv Y (fun n => ε ^ V.l ^ n) := fun N i μ => by
    obtain ⟨n0, h⟩ := lSmall_holds C V O dd Y (fun n => ε ^ V.l ^ (n + 1)) (fun n => ε ^ V.l ^ n)
      (pow_cong hl2 hε) N i μ
    exact ⟨n0, h⟩
  have cvB : ActCv Y (fun n => star ε ^ V.l ^ n) := fun N i μ => by
    obtain ⟨n0, h⟩ := lSmall_holds C V O dd Y (fun n => star ε ^ V.l ^ (n + 1)) (fun n => star ε ^ V.l ^ n)
      (pow_cong hl2 hεs) N i μ
    exact ⟨n0, h⟩
  have sA : (fun n => star (ε ^ V.l ^ n)) = fun n => star ε ^ V.l ^ n := funext fun n => star_pow _ _
  obtain ⟨e, eb, he, heb, hib, hadj⟩ := adj_seq hAdj Y (fun n => ε ^ V.l ^ n) cvA (by rw [sA]; exact cvB)
  simp only [star_pow] at heb
  have e1 : linAct e u0 = (1 : C) • u0 :=
    linAct_of_lim Y he (χ := fun n => p.em a0 ε ^ V.l ^ n) (fun n => by rw [heig, map_pow]) (tends_pow_one (hε1 a0))
  rw [one_smul] at e1
  obtain ⟨b, hb⟩ := hPL C V O dd Y d I0 p (star ε) hεs hεs1 hεsx eb heb v
  obtain ⟨wd, hwd, hsat⟩ := p.e_sat
  have hbint : ∀ c, V.Ge 0 (b c) := by
    intro c
    have e : b c = ∑ x, linAct eb v x * wd x c := by
      rw [hb]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ c', ∑ x, b c' * p.e c' x * wd x c = b c' * (if c' = c then 1 else 0) := by
        intro c'
        rw [← hsat c' c, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e]
    exact VF.Ge.sum fun x _ => (linAct_int hib hv x).mul_int (hwd x c)
  have h := hadj u0 hu0 hV1 v hv
  rw [e1, hb, aLin_sum_right] at h
  have e2 : Y.aLin u0 v = (Y.aLin u0 v - ∑ c, b c * Y.aLin u0 (p.e c)) + ∑ c, b c * Y.aLin u0 (p.e c) := by ring
  rw [e2]
  exact mm_add h (mm_sum _ _ fun c _ => mm_mul_ge' (hbint c) (hq c))
end Formalism.L2.FormalSeriesBounds
