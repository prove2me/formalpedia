-- Prove2me | solution 1 for GlobalTheory.SW.DblAdm.admissible_of_sum_translates_quadraticCharacter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:37:41.263293+00:00
-- url     : https://prove2.me/submissions/ed68b0d5-a295-4e8c-8d06-c1e5782bd638

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacterStatement
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_3c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleDoubledHermitianThetaFamily
import Theorems.hex_d3.hex_05.Thm_GlobalTheory_SW_DblAdm_mul_mem_tens
import Theorems.hex_6f.hex_5b.Thm_GlobalTheory_SW_DblAdm_mem_tens_mul
import Theorems.hex_80.hex_12.Thm_GlobalTheory_SW_DblAdm_smul_mem_tens
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_SW_DblAdm_exists_nat_mul_le
import Theorems.hex_87.hex_0b.Thm_GlobalTheory_SW_DblAdm_nat_mem
import Theorems.hex_7a.hex_7f.Thm_GlobalTheory_SW_DblAdm_mem_of_cop
import Theorems.hex_f6.hex_ee.Thm_GlobalTheory_SW_DblAdm_span_stdL
import Theorems.hex_69.hex_c2.Thm_GlobalTheory_SW_DblAdm_exp_trace_add
import Theorems.hex_c8.hex_dd.Thm_GlobalTheory_SW_DblAdm_colsIn_iff
import Theorems.hex_9e.hex_f9.Thm_GlobalTheory_SW_DblAdm_isIntegral_pair
import Theorems.hex_3c.hex_25.Thm_GlobalTheory_SW_DblAdm_ccT_add
import Theorems.hex_d4.hex_51.Thm_GlobalTheory_SW_DblAdm_ccT_nat
import Theorems.hex_73.hex_89.Thm_GlobalTheory_SW_DblAdm_heisH_apply
import Theorems.hex_ed.hex_24.Thm_GlobalTheory_SW_DblAdm_trace_unitary
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_82.hex_64.Thm_GlobalTheory_SW_Base_ccT_ccT
import Theorems.hex_4e.hex_fd.Thm_GlobalTheory_SW_Base_ccT_mul
import Theorems.hex_77.hex_e2.Thm_GlobalTheory_SW_Base_moves_ccT
import Theorems.hex_df.hex_35.Thm_GlobalTheory_SW_Base_nat_smul_mem
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_SW_Base_stdL_mem_Vset
import Theorems.hex_13.hex_08.Thm_GlobalTheory_SW_DiagSplit_ccT_add
import Theorems.hex_ec.hex_3f.Thm_GlobalTheory_SW_HAct_ccT_ccT
import Theorems.hex_58.hex_bb.Thm_GlobalTheory_SW_HAct_ccT_mul
import Theorems.hex_b9.hex_f1.Thm_GlobalTheory_SW_HeisH_heisH_apply
import Theorems.hex_c8.hex_3a.Thm_GlobalTheory_SW_RecSum_mul_mem_tens
import Theorems.hex_38.hex_a3.Thm_GlobalTheory_SW_TensLat_smul_mem_tens
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblAdm
variable {E : Type} [Field E] [NumberField E] {n r : ℕ}
variable [IsCMField E]
namespace GlobalTheory.SW.DblAdm
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n r M : ℕ), 0 < M → ∀ K K₀ : Lt E r, K.FG → Submodule.span E (K : Set (Fin r → E)) = ⊤ → K₀.FG → ∀ (B β : Matrix (Fin r) (Fin r) E) (t : ℂ) (J : Type) [Fintype J] (a : J → J → ℂ) (P : J → Matrix (Fin n) (Fin r) E → Prop) (F : Fam E n r), (∀ h : Matrix (Fin n) (Fin n) E, (∃ s : ℕ, 0 < s ∧ s.Coprime M ∧ ∃ z : Matrix (Fin n) (Fin n) E, IntM z ∧ (s : E) • (h - 1) = (M : E) • z) → ∀ k y, P k y → P k (h * y)) → (∀ Λ ∈ Vset E n M, ∃ c : J → Matrix (Fin n) (Fin r) E, ∀ k, c k ∈ tens Λ K₀ ∧ P k (c k)) → (∀ Λ ∈ Vset E n M, ∀ c : J → Matrix (Fin n) (Fin r) E, (∀ k, c k ∈ tens Λ K₀ ∧ P k (c k)) → ∀ x, F Λ x = ∑ k, ∑ k', a k k' * heisH (c k - c k') ((c k + c k') * B) (fun x => if x ∈ tens Λ K then t * cexp (π * I * ((Algebra.trace ℚ E (x * β * ccT x).trace : ℚ) : ℂ)) else 0) x) → ∃ R, admitted M R F := by
  intro E _ _ _ n r M hM K K₀ hK hKs hK₀ B β t J _ a P F hP hex hF
  let f : Matrix (Fin r) (Fin r) E → (Fin r → E) →ₗ[𝓞 E] (Fin r → E) := fun C =>
    (Matrix.vecMulLinear C).restrictScalars (𝓞 E)
  have hS : (stdL E r).FG := (Base.stdL_mem_Vset r 1).1
  obtain ⟨N, hN, H⟩ := exists_nat_mul_le (K := K ⊔ (K₀ ⊔ (K₀.map (f B) ⊔ (K.map (f β) ⊔
    (K.map (f (ccT β)) ⊔ (stdL E r).map (f β))))))
    (hK.sup (hK₀.sup ((hK₀.map _).sup ((hK.map _).sup ((hK.map _).sup (hS.map _)))))) span_stdL
  obtain ⟨N', hN', H'⟩ := exists_nat_mul_le hS hKs
  have l := fun (A A' : Lt E r) u => Submodule.mem_sup_left (S := A) (T := A') (x := u)
  have l' := fun (A A' : Lt E r) u => Submodule.mem_sup_right (S := A) (T := A') (x := u)
  have H1 : ∀ u ∈ K, (N : E) • u ∈ stdL E r := fun u hu => H _ (l _ _ _ hu)
  have H2 : ∀ u ∈ K₀, (N : E) • u ∈ stdL E r := fun u hu => H _ (l' _ _ _ (l _ _ _ hu))
  have H3 : ∀ u ∈ K₀, (N : E) • (u ᵥ* B) ∈ stdL E r := fun u hu =>
    H _ (l' _ _ _ (l' _ _ _ (l _ _ _ ⟨u, hu, rfl⟩)))
  have H4 : ∀ u ∈ K, (N : E) • (u ᵥ* β) ∈ stdL E r := fun u hu =>
    H _ (l' _ _ _ (l' _ _ _ (l' _ _ _ (l _ _ _ ⟨u, hu, rfl⟩))))
  have H5 : ∀ u ∈ K, (N : E) • (u ᵥ* ccT β) ∈ stdL E r := fun u hu =>
    H _ (l' _ _ _ (l' _ _ _ (l' _ _ _ (l' _ _ _ (l _ _ _ ⟨u, hu, rfl⟩)))))
  have H6 : ∀ u ∈ stdL E r, (N : E) • (u ᵥ* β) ∈ stdL E r := fun u hu =>
    H _ (l' _ _ _ (l' _ _ _ (l' _ _ _ (l' _ _ _ (l' _ _ _ ⟨u, hu, rfl⟩)))))
  clear H l l'
  have eR : ∀ y : Matrix (Fin n) (Fin r) E,
      ((2 * N * N' : ℕ) : E) • y = ((2 * N' : ℕ) : E) • (N : E) • y := fun y => by
    rw [smul_smul]; congr 1; push_cast; ring
  have eR' : ∀ y : Matrix (Fin n) (Fin r) E,
      ((2 * N * N' : ℕ) : E) • y = ((2 * N : ℕ) : E) • (N' : E) • y := fun y => by
    rw [smul_smul]; congr 1; push_cast; ring
  have ni : ∀ k : ℕ, IsIntegral ℤ (k : E) := fun k => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := E) (x := (k : ℤ))
  refine ⟨2 * N * N', ⟨hM, by positivity⟩, ?_, ?_, ?_, ?_⟩
  · intro h hh Λ hΛ Λ' hΛ' hm x
    obtain ⟨c, hc⟩ := hex Λ hΛ
    rw [hF Λ hΛ c hc, hF Λ' hΛ' (fun k => h * c k) fun k =>
      ⟨mul_mem_tens (fun v hv => (hm v).1 hv) (hc k).1, hP h hh.2 k _ (hc k).2⟩]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    have e : ∀ z : Matrix (Fin n) (Fin r) E, h * z ∈ tens Λ' K ↔ z ∈ tens Λ K := fun z =>
      ⟨fun hz => by
        have := mul_mem_tens (fun v hv => (Base.moves_ccT hh.1 hm v).1 hv) hz
        rwa [← Matrix.mul_assoc, hh.1, Matrix.one_mul] at this,
      mul_mem_tens fun v hv => (hm v).1 hv⟩
    simp only [heisH_apply, ← Matrix.mul_sub, ← Matrix.mul_add, e, Matrix.mul_assoc h _ B,
      Matrix.mul_assoc h _ β, trace_unitary hh.1]
  · intro Λ hΛ x hx
    obtain ⟨c, hc⟩ := hex Λ hΛ
    rw [hF Λ hΛ c hc] at hx
    obtain ⟨k, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨k', -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    rw [heisH_apply] at hx
    have h1 : x - (c k - c k') ∈ tens Λ K := by
      by_contra h; simp [h] at hx
    rw [colsIn_iff, eR, ← sub_add_cancel x (c k - c k'), smul_add (N : E)]
    exact nat_mem _ (add_mem (smul_mem_tens H1 h1)
      (smul_mem_tens H2 (sub_mem (hc k).1 (hc k').1)))
  · intro Λ hΛ x y hy
    obtain ⟨c, hc⟩ := hex Λ hΛ
    rw [colsIn_iff] at hy
    rw [hF Λ hΛ c hc, hF Λ hΛ c hc]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    have hb := isIntegral_pair hΛ (mem_tens_mul H3 (add_mem (hc k).1 (hc k').1)) hy
    have hR : ((2 * N * N' : ℕ) : E) • y ∈ tens Λ K := by
      rw [eR']; exact nat_mem _ (smul_mem_tens H' hy)
    rw [heisH_apply, heisH_apply]
    generalize (c k + c k') * B = b at hb ⊢
    generalize c k - c k' = d
    congr 2
    · rw [add_sub_right_comm]
      generalize x - d = z
      by_cases hz : z ∈ tens Λ K
      · rw [if_pos hz, if_pos (add_mem hz hR)]
        have h1 := isIntegral_pair hΛ hy (mem_tens_mul H5 hz)
        have h2 := isIntegral_pair hΛ (mem_tens_mul H4 hz) hy
        have h3 := isIntegral_pair hΛ (mem_tens_mul H6 hy) hy
        rw [← exp_trace_add (t := (z * β * ccT z).trace)
          ((ni N').mul ((h1.add h2).add ((ni (2 * N * N')).mul h3)))]
        congr 6
        simp only [ccT_add, ccT_nat, Base.ccT_mul, Base.ccT_ccT, Matrix.add_mul, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
          Matrix.mul_assoc]
        push_cast
        ring
      · rw [if_neg hz, if_neg fun h => hz ((AddSubgroup.add_mem_cancel_right _ hR).1 h)]
    · rw [← exp_trace_add (t := (b * ccT (x + x - d)).trace) ((ni (2 * N')).mul hb),
        show ∀ w, x + w + (x + w) - d = x + x - d + w + w from fun w => by abel]
      generalize x + x - d = z
      congr 4
      simp only [ccT_add, ccT_nat, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      push_cast
      ring
  · rintro Λ hΛ Λ' hΛ' ⟨s, hs, hsc, h1, h2⟩ x hx hx'
    obtain ⟨c, hc⟩ := hex Λ hΛ
    have hsM : s.Coprime M := Nat.Coprime.coprime_mul_left_right hsc
    have hsR : s.Coprime (2 * N * N') := Nat.Coprime.coprime_mul_right_right hsc
    have hsR' : s.Coprime (N' * (2 * N * N')) :=
      Nat.Coprime.mul_right (Nat.Coprime.coprime_mul_left_right hsR) hsR
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.2 hM).ne'
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hs)).1
      (Nat.ModEq.pow_totient hsM).symm
    have hm' : ((s ^ M.totient : ℕ) : E) - 1 = M * m := by
      rw [← Nat.cast_mul, ← hm, Nat.cast_sub (Nat.one_le_pow _ _ hs), Nat.cast_one]
    have hp : ∀ k, P k ((((s ^ M.totient : ℕ) : E) • (1 : Matrix (Fin n) (Fin n) E)) * c k) :=
      fun k => hP _ ⟨1, one_pos, Nat.coprime_one_left M, (m : E) • 1, fun i i' => by
        by_cases h : i = i'
        · simpa [h] using ni m
        · simpa [h] using isIntegral_zero, by
        rw [Nat.cast_one, one_smul, smul_smul, ← hm', sub_smul, one_smul]⟩ k _ (hc k).2
    have g1 : ∀ k, (((s ^ M.totient : ℕ) : E) • (1 : Matrix (Fin n) (Fin n) E)) * c k ∈
        tens Λ K₀ := fun k => mul_mem_tens (fun v hv => by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]; exact Base.nat_smul_mem _ _ hv) (hc k).1
    have g2 : ∀ k, (((s ^ M.totient : ℕ) : E) • (1 : Matrix (Fin n) (Fin n) E)) * c k ∈
        tens Λ' K₀ := fun k => mul_mem_tens (fun v hv => by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, hj, pow_succ, Nat.cast_mul, mul_smul]
      exact Base.nat_smul_mem _ _ (h1 v hv)) (hc k).1
    rw [hF Λ hΛ _ fun k => ⟨g1 k, hp k⟩, hF Λ' hΛ' _ fun k => ⟨g2 k, hp k⟩]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    have key : ∀ (A A' : Lt E n) (d : Matrix (Fin n) (Fin r) E), (∀ v ∈ A, (s : E) • v ∈ A') →
        ColsIn A' (((2 * N * N' : ℕ) : E) • x) → d ∈ tens A' K₀ → x - d ∈ tens A K →
        x - d ∈ tens A' K := by
      intro A A' d hA hx hd hz
      refine mem_of_cop hsR' ?_ ?_
      · have := mul_mem_tens (h := (s : E) • 1) (Λ' := A') (fun v hv => by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]; exact hA v hv) hz
        rwa [Matrix.smul_mul, Matrix.one_mul] at this
      · rw [Nat.cast_mul, mul_smul, smul_sub]
        refine smul_mem_tens H' (sub_mem ((colsIn_iff _ _).1 hx) ?_)
        rw [eR]
        exact nat_mem _ (smul_mem_tens H2 hd)
    rw [heisH_apply, heisH_apply, if_congr ⟨key Λ Λ' _ h1 hx' (sub_mem (g2 k) (g2 k')),
      key Λ' Λ _ h2 hx (sub_mem (g1 k) (g1 k'))⟩ rfl rfl]
end GlobalTheory.SW.DblAdm
