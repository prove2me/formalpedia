-- Prove2me | solution 1 for GlobalTheory.DepthBound.val_eigen_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:49:36.65042+00:00
-- url     : https://prove2.me/submissions/f7bcb824-c690-46ae-b9d3-cf5c8b05a4a3

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_03.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DofIterSmulDir
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_3b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinPartEigenMemRange
import Definitions.hex_6d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValColumnsCongr
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffProdLeadingMinors
import Definitions.hex_16.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinors
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinorsOfColumnJets
import Definitions.hex_da.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValLeOfMemSpan
import Theorems.hex_aa.hex_54.Thm_GlobalTheory_DepthBound_minorMonomial_support
import Theorems.hex_e4.hex_7f.Thm_GlobalTheory_DepthBound_map_minorsP
import Theorems.hex_49.hex_d9.Thm_GlobalTheory_DepthBound_eval_minorsP
import Theorems.hex_05.hex_9e.Thm_GlobalTheory_DepthBound_sum_prod_restrict
import Theorems.hex_f2.hex_a8.Thm_GlobalTheory_DepthBound_nabVal_smul_dir
import Theorems.hex_51.hex_ab.Thm_GlobalTheory_DepthBound_nabVal_zero
import Theorems.hex_ab.hex_f9.Thm_GlobalTheory_DepthBound_toK_map
import Theorems.hex_51.hex_e3.Thm_GlobalTheory_DepthBound_FK_map
import Theorems.hex_08.hex_5d.Thm_GlobalTheory_DepthBound_actK_map
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_DepthBound_isCanonGauge_map
import Theorems.hex_70.hex_40.Thm_GlobalTheory_DepthBound_hL_map
import Theorems.hex_47.hex_5b.Thm_GlobalTheory_DepthBound_dAct_map
import Theorems.hex_9c.hex_e0.Thm_GlobalTheory_DepthBound_nabVal_map
import Theorems.hex_f7.hex_e8.Thm_GlobalTheory_DepthBound_mem_span_of_val_le
import Theorems.hex_02.hex_47.Thm_GlobalTheory_DepthBound_val_le_of_mem_span
import Theorems.hex_ba.hex_8f.Thm_GlobalTheory_DepthBound_val_prod_le
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_d3.hex_aa.Thm_GlobalTheory_InvDerMap_map_Dof
import Theorems.hex_c5.hex_99.Thm_GlobalTheory_bilinPart_eigen_mem_range
import Theorems.hex_e8.hex_af.Thm_GlobalTheory_nabVal_columns_congr
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamGerm
open GlobalTheory GlobalTheory.DepthBound
namespace GlobalTheory.DepthBound
theorem _root_.solution {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] {F : Type} [Field F]
    [CharZero F] [Algebra R F] (v : AddValuation F (WithTop ℚ)) (φ : R →+* TWO.Ov v)
    (hφ : (algebraMap (TWO.Ov v) F).comp φ = algebraMap R F) (B : FB R d O) (h : PS F 2 d) (hh : B.IsCanonGauge F h)
    (w0 a : O) (p k : ℕ) (hp0 : p ≠ 0) (hp : ¬ IsUnit (p : TWO.Ov v)) (hcop : ∃ u u' : O, u * a + u' * star a = 1)
    (ω : PS R 1 d) (hω1 : constantCoeff ω = 1)
    (hω : FB.toK F ω = FB.expS F (ev (n := 1) ![B.actK F a] (B.hL F h w0) - (p : F) • B.hL F h w0))
    {T : Type} [Fintype T] [DecidableEq T] {rk : T → ℕ} (τ : T → O →+* TWO.Ov v)
    (e : (Σ t, Fin (rk t)) → Fin d → TWO.Ov v)
    (he : ∀ (c : O) l, (dAct F B c).mulVec (fun i => (e l i : F)) = (τ l.1 c : F) • fun i => (e l i : F))
    (Z : T → Prop) (hZ : ∀ t, Z t → τ t a ∈ Ideal.span {(p : TWO.Ov v)})
    {n : ℕ} (S : Finset (Fin n)) (col : ∀ t, Fin (rk t) → Fin n) (m : ∀ t, Fin (rk t) → ℕ)
    (hS : ∀ t i, Z t → col t i ∈ S) (hm : ∀ t, ¬ Z t → ∀ s, m t s = 0)
    (yy : (Σ t, Fin (rk t)) × Fin n → TWO.Ov v) (f : Fin n → PS (TWO.Ov v) 1 d)
    (hf0 : ∀ b ∈ S, v (constantCoeff (FB.toK F (f b))) = 0)
    (hf : ∀ b ∈ S, ∀ l, Z l.1 → ∀ mo, v (p : F) ≤ v (coeff mo (Dof (B.FK F) (fun i => (e l i : F)) (FB.toK F (f b)) -
      C (yy (l, b) : F) * FB.toK F (f b))))
    (γ ep : ℚ) (hep : v (p : F) = (ep : ℚ))
    (hy : ∀ t, Z t → ∀ s : Fin (rk t), v (((Matrix.of fun a i : Fin (s.val + 1) =>
      yy (⟨t, Fin.castLE s.isLt a⟩, col t (Fin.castLE s.isLt i))).det : TWO.Ov v) : F) ≤ ((s.val + 1) * γ : ℚ))
    (hD : (∑ t, ∑ s : Fin (rk t), m t s * (s.val + 1) : ℕ) * γ < ep) :
    v (∑ mo ∈ (minorsP F col m).support, (minorsP F col m).coeff mo * ∏ b ∈ S,
      B.nabVal F h w0 (k * p) (FB.toK F (f b) * FB.toK F ω ^ k) (fun l i => (e l i : F))
        (MvPolynomial.monomial (colM mo b) 1)) ≤ ((∑ t, ∑ s : Fin (rk t), m t s * (s.val + 1) : ℕ) * γ : ℚ) := by
  classical
  have hpF : ((p : TWO.Ov v) : F) = p := map_natCast (TWO.Ov v).subtype p
  have hmax : ∀ x ∈ Ideal.span {(p : TWO.Ov v)}, x ∈ IsLocalRing.maximalIdeal (TWO.Ov v) :=
    fun x hx => (Ideal.span_singleton_le_iff_mem _).2 hp hx
  let e₁ : (Σ t, Fin (rk t)) → Fin d → TWO.Ov v := fun l => if Z l.1 then e l else 0
  let α : (Σ t, Fin (rk t)) → TWO.Ov v := fun l => if Z l.1 then τ l.1 a else 0
  let y₁ : (Σ t, Fin (rk t)) × Fin n → TWO.Ov v := fun x => if Z x.1.1 ∧ x.2 ∈ S then yy x else 0
  let f₁ : Fin n → PS (TWO.Ov v) 1 d := fun b => if b ∈ S then f b else 1
  have hB' := isCanonGauge_map B h φ hφ hh
  obtain ⟨ρ, hρ, hval⟩ := nabVal_columns_congr (TWO.Ov v) d O F (FBMap.mapFB φ B) h hB' w0 a p k
    (MvPowerSeries.map φ ω) (by rw [toK_map φ hφ, actK_map B φ hφ, hL_map B h φ hφ, hω])
    (Ideal.span {(p : TWO.Ov v)}) _ e₁ α
    (fun l => by
      by_cases hl : Z l.1
      · simpa only [α, if_pos hl] using hZ _ hl
      · simp only [α, if_neg hl]; exact Ideal.zero_mem _)
    (fun l => by
      rw [dAct_map B φ hφ]
      by_cases hl : Z l.1
      · simp only [e₁, α, if_pos hl]; exact he a l
      · simp only [e₁, α, if_neg hl, Pi.zero_apply, map_zero, zero_smul]
        exact Matrix.mulVec_zero _)
    (fun l l' => by
      rw [dAct_map B φ hφ]
      by_cases hl : Z l.1
      · by_cases hl' : Z l'.1
        · simp only [e₁, if_pos hl, if_pos hl']
          obtain ⟨u, u', huu⟩ := hcop
          have h1 : τ l'.1 (star a) ∉ IsLocalRing.maximalIdeal (TWO.Ov v) := fun hx => by
            have := congrArg (τ l'.1) huu
            rw [map_add, map_mul, map_mul, map_one] at this
            exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 (this ▸
              Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hmax _ (hZ _ hl'))) (Ideal.mul_mem_left _ _ hx)))
          have h2 : IsUnit (τ l.1 a - τ l'.1 (star a)) := by
            by_contra hx
            have := Ideal.sub_mem _ (hmax _ (hZ _ hl)) ((IsLocalRing.mem_maximalIdeal _).2 hx)
            rw [sub_sub_cancel] at this
            exact h1 this
          have h3 := bilinPart_eigen_mem_range (TWO.Ov v) d O F _ h hB' a (e l) (e l') _ _
            (by rw [dAct_map B φ hφ]; exact he a l) (by rw [dAct_map B φ hφ]; exact he (star a) l') h2
          have h4 := he w0 l'
          change (dAct F B w0).mulVec (fun i => algebraMap (TWO.Ov v) F (e l' i)) =
            algebraMap (TWO.Ov v) F (τ l'.1 w0) • fun i => algebraMap (TWO.Ov v) F (e l' i) at h4
          rw [h4, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
          exact Subring.mul_mem _ ⟨_, rfl⟩ h3
        · simp only [e₁, if_neg hl', Pi.zero_apply, map_zero]
          rw [show (fun _ : Fin d => (0 : F)) = 0 from rfl, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
          exact Subring.zero_mem _
      · simp only [e₁, if_neg hl, Pi.zero_apply, map_zero]
        rw [show (fun _ : Fin d => (0 : F)) = 0 from rfl, zero_dotProduct]
        exact Subring.zero_mem _)
    n f₁ y₁
    (fun l b mo => by
      by_cases hl : Z l.1
      · by_cases hb : b ∈ S
        · refine mem_span_of_val_le v _ _ (by rw [hpF]; exact_mod_cast hp0) ?_
          rw [hpF]
          refine (hf b hb l hl mo).trans_eq (congrArg v ?_)
          simp only [e₁, f₁, y₁, if_pos hl, if_pos hb, if_pos (And.intro hl hb)]
          change _ = algebraMap (TWO.Ov v) F (coeff mo (Dof (FBMap.mapFB φ B).G.F (e l) (f b) - C (yy (l, b)) * f b))
          rw [← coeff_map]
          refine congrArg (coeff mo) (Eq.symm ?_)
          rw [map_sub, map_mul, map_C, InvDerMap.map_Dof, ← FK_map B φ hφ]
          rfl
        · simp [f₁, y₁, hb, Dof]
      · simp [e₁, y₁, hl, Dof])
    (minorsP (TWO.Ov v) col m)
  have hinj : Function.Injective (algebraMap (TWO.Ov v) F) := Subtype.val_injective
  rw [sum_prod_restrict S (minorsP F col m) (fun mo hmo l b hb => by
      obtain ⟨hz, i, rfl⟩ := minorMonomial_support col m Z hm hmo l b hb
      exact hS _ i hz)
    (fun b mo => B.nabVal F h w0 (k * p) (FB.toK F (f b) * FB.toK F ω ^ k) (fun l i => (e l i : F))
        (MvPolynomial.monomial mo 1))
    (fun b mo => (FBMap.mapFB φ B).nabVal F h w0 (p * k) (FB.toK F (f₁ b * MvPowerSeries.map φ ω ^ k))
      (fun l i => algebraMap (TWO.Ov v) F (e₁ l i)) (MvPolynomial.monomial mo 1))
    (fun mo hmo b hb => by
      have e1 : (fun l i => algebraMap (TWO.Ov v) F (e₁ l i)) =
          fun l => (if Z l.1 then (1 : F) else 0) • fun i => (e l i : F) := by
        funext l i
        by_cases hl : Z l.1 <;> simp [e₁, hl]
      have e2 : ∏ l, (if Z l.1 then (1 : F) else 0) ^ colM mo b l = 1 := Finset.prod_eq_one fun l _ => by
        by_cases hl : Z l.1
        · rw [if_pos hl, one_pow]
        · have : colM mo b l = 0 := by
            by_contra hx
            exact hl (minorMonomial_support col m Z hm hmo l b hx).1
          rw [this, pow_zero]
      beta_reduce
      rw [nabVal_map B h φ hφ, e1, nabVal_smul_dir, e2, one_mul, mul_comm p k, FB.toK, FB.toK, FB.toK, map_mul, map_pow,
        ← FB.toK, ← FB.toK, ← FB.toK, ← FB.toK, toK_map φ hφ]
      simp only [f₁, if_pos hb])
    (fun b hb => by
      beta_reduce
      rw [nabVal_zero _ h hB']
      simp [f₁, hb, hω1])]
  rw [← map_minorsP (algebraMap (TWO.Ov v) F), MvPolynomial.support_map_of_injective _ hinj]
  simp only [MvPolynomial.coeff_map]
  rw [hval, map_add]
  have hmain : v (algebraMap (TWO.Ov v) F (MvPolynomial.eval y₁ (minorsP (TWO.Ov v) col m) *
      ∏ b, constantCoeff (f₁ b))) ≤ ((∑ t, ∑ s : Fin (rk t), m t s * (s.val + 1) : ℕ) * γ : ℚ) := by
    rw [map_mul, v.map_mul, map_prod, eval_minorsP, map_prod]
    refine (add_le_add (val_prod_le v _ _ (fun t => ∑ s : Fin (rk t), (m t s * (s.val + 1) : ℕ) * γ) fun t _ => ?_)
      (val_prod_le v _ _ (fun _ => 0) fun b _ => ?_)).trans (le_of_eq ?_)
    · rw [map_prod]
      refine val_prod_le v _ _ _ fun s _ => ?_
      rw [map_pow, v.map_pow]
      by_cases ht : Z t
      · have e3 : (Matrix.of fun a i : Fin (s.val + 1) =>
            y₁ (⟨t, Fin.castLE s.isLt a⟩, col t (Fin.castLE s.isLt i))) = Matrix.of fun a i : Fin (s.val + 1) =>
            yy (⟨t, Fin.castLE s.isLt a⟩, col t (Fin.castLE s.isLt i)) := by
          ext1 a i
          exact if_pos ⟨ht, hS _ _ ht⟩
        rw [e3]
        refine (nsmul_le_nsmul_right (hy t ht s) _).trans (le_of_eq ?_)
        rw [← WithTop.coe_nsmul]
        congr 1
        push_cast
        ring
      · simp [hm t ht]
    · by_cases hb : b ∈ S
      · have := hf0 b hb
        rw [constantCoeff_map] at this
        simp only [f₁, if_pos hb, this]
        rfl
      · simp [f₁, hb]
    · rw [← WithTop.coe_add]
      congr 1
      simp [Finset.sum_mul]
  have hρ' : ((ep : ℚ) : WithTop ℚ) ≤ v (algebraMap (TWO.Ov v) F ρ) := by
    rw [← hep, ← hpF]; exact val_le_of_mem_span v hρ
  rw [v.map_add_eq_of_lt_left (lt_of_le_of_lt hmain (lt_of_lt_of_le (by exact_mod_cast hD) hρ'))]
  exact hmain
end GlobalTheory.DepthBound
