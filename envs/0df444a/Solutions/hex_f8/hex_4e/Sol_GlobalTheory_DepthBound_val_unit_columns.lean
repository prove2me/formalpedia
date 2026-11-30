-- Prove2me | solution 1 for GlobalTheory.DepthBound.val_unit_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:53:32.800922+00:00
-- url     : https://prove2.me/submissions/cc51f732-ea38-4c7a-b525-20ca6698bc0f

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
import Theorems.hex_05.hex_9e.Thm_GlobalTheory_DepthBound_sum_prod_restrict
import Theorems.hex_f2.hex_a8.Thm_GlobalTheory_DepthBound_nabVal_smul_dir
import Theorems.hex_29.hex_06.Thm_GlobalTheory_DepthBound_const_of_canon
import Theorems.hex_51.hex_ab.Thm_GlobalTheory_DepthBound_nabVal_zero
import Theorems.hex_9a.hex_a0.Thm_GlobalTheory_DepthBound_val_factorial
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_a2.hex_dc.Thm_GlobalTheory_LeadingMinors_coeff_prod_leading_minors
import Theorems.hex_99.hex_d7.Thm_GlobalTheory_SymbolCols_sum_degree_colM
import Theorems.hex_b7.hex_6d.Thm_GlobalTheory_nabVal_pullback_monomial
import Theorems.hex_d3.hex_36.Thm_GlobalTheory_sum_prod_nabVal_leading_minors_of_column_jets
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
    [CharZero F] [Algebra R F] (v : AddValuation F (WithTop ℚ)) (B : FB R d O) (h : PS F 2 d)
    (hh : B.IsCanonGauge F h) (w0 a : O) (p k : ℕ) (hp' : p.Prime) (hp : ¬ IsUnit (p : TWO.Ov v)) (ω : PS R 1 d)
    (hω : FB.toK F ω = FB.expS F (ev (n := 1) ![B.actK F a] (B.hL F h w0) - (p : F) • B.hL F h w0))
    {T : Type} [Fintype T] [DecidableEq T] {rk : T → ℕ} (τ : T → O →+* TWO.Ov v)
    (e : (Σ t, Fin (rk t)) → Fin d → TWO.Ov v)
    (he : ∀ l, (dAct F B a).mulVec (fun i => (e l i : F)) = (τ l.1 a : F) • fun i => (e l i : F))
    (Z : T → Prop) (hZ : ∀ t, Z t → IsUnit (τ t a)) (lam : (Σ t, Fin (rk t)) → Fin d → TWO.Ov v)
    (hlam : ∀ l l', ∑ s, lam l s * e l' s = if l = l' then 1 else 0)
    {n : ℕ} (S : Finset (Fin n)) (col : ∀ t, Fin (rk t) → Fin n) (m : ∀ t, Fin (rk t) → ℕ)
    (hcol : ∀ t, Function.Injective (col t))
    (hS : ∀ t i, Z t → col t i ∈ S) (hm : ∀ t, ¬ Z t → ∀ s, m t s = 0)
    (hD : ∑ t, ∑ s : Fin (rk t), m t s * (s.val + 1) < p) :
    ∃ (g : Fin n → PS F 1 d) (nb : Fin n → ℕ), (∀ b mo, 0 ≤ v (coeff mo (g b))) ∧
      ∑ b, nb b = ∑ t, ∑ s : Fin (rk t), m t s * (s.val + 1) ∧ ∀ f : Fin n → PS F 1 d,
      (∀ b ∈ S, ∀ mo : Fin 1 × Fin d →₀ ℕ, mo.degree ≤ nb b → coeff mo (f b) = coeff mo (g b)) →
      v (∑ mo ∈ (minorsP F col m).support, (minorsP F col m).coeff mo * ∏ b ∈ S,
        B.nabVal F h w0 (k * p) (ev (n := 1) ![B.actK F a] (f b) * FB.toK F ω ^ k) (fun l i => (e l i : F))
          (MvPolynomial.monomial (colM mo b) 1)) = 0 := by
  classical
  let sc : (Σ t, Fin (rk t)) → (TWO.Ov v)ˣ := fun l => if hl : Z l.1 then (hZ _ hl).unit else 1
  let lam' : (Σ t, Fin (rk t)) → Fin d → TWO.Ov v := fun l i => ((sc l)⁻¹ : (TWO.Ov v)ˣ) * lam l i
  let u' : (Σ t, Fin (rk t)) → Fin d → F := fun l => ((sc l : TWO.Ov v) : F) • fun i => (e l i : F)
  obtain ⟨al, hal⟩ : ∃ al : (Σ t, Fin (rk t)) × Fin n →₀ ℕ, al = ∑ τ, ∑ s : Fin (rk τ), m τ s •
    ∑ a : Fin (s.val + 1), Finsupp.single ((⟨τ, Fin.castLE s.isLt a⟩ : Σ τ : T, Fin (rk τ)),
      col τ (Fin.castLE s.isLt a)) 1 := ⟨_, rfl⟩
  obtain ⟨hc1, -, hdeg, -⟩ := LeadingMinors.coeff_prod_leading_minors F T rk n col m hcol (minorsP F col m) al rfl hal
  have hsup : al ∈ (minorsP F col m).support := MvPolynomial.mem_support_iff.2 (by rw [hc1]; exact one_ne_zero)
  have hcols : ∀ mo ∈ (minorsP F col m).support, ∀ l b, mo (l, b) ≠ 0 → b ∈ S := fun mo hmo l b hb => by
    obtain ⟨hz, i, rfl⟩ := minorMonomial_support col m Z hm hmo l b hb
    exact hS _ i hz
  let g : Fin n → PS F 1 d := fun b =>
    ∏ l, (∑ i, C (lam' l i : F) * (X ((0 : Fin 1), i) : PS F 1 d)) ^ al (l, b)
  refine ⟨g, fun b => (colM al b).degree, fun b mo => ?_, (SymbolCols.sum_degree_colM al).trans hdeg, fun f hf => ?_⟩
  · have : g b = MvPowerSeries.map (algebraMap (TWO.Ov v) F)
        (∏ l, (∑ i, C (lam' l i) * (X ((0 : Fin 1), i) : PS (TWO.Ov v) 1 d)) ^ al (l, b)) := by
      simp only [map_prod, map_pow, map_sum, map_mul, map_C, map_X]
      rfl
    rw [this, coeff_map]
    exact TWO.v_nonneg v _
  let f₂ : Fin n → PS F 1 d := fun b => if b ∈ S then f b else g b
  have key := sum_prod_nabVal_leading_minors_of_column_jets R d O F B h (const_of_canon B h hh) w0 k T rk n col m hcol
    (minorsP F col m) al rfl hal u' (fun _ l i => (lam' l i : F)) (fun b l l' _ _ => by
      have h1 : ∑ i, lam' l i * ((sc l' : TWO.Ov v) * e l' i) = if l = l' then 1 else 0 := by
        have : ∀ i, lam' l i * ((sc l' : TWO.Ov v) * e l' i) =
            (((sc l)⁻¹ : (TWO.Ov v)ˣ) * (sc l' : TWO.Ov v)) * (lam l i * e l' i) := fun i => by
          simp only [lam']; ring
        simp only [this]
        rw [← Finset.mul_sum, hlam]
        split_ifs with hl
        · rw [hl, Units.inv_mul, mul_one]
        · rw [mul_zero]
      have h2 := congrArg (algebraMap (TWO.Ov v) F) h1
      rw [map_sum, apply_ite (algebraMap (TWO.Ov v) F), map_one, map_zero] at h2
      exact h2)
    (fun _ => 1) f₂ (fun b mo hmo => by
      rw [one_mul]
      by_cases hb : b ∈ S
      · simp only [f₂, if_pos hb]; exact hf b hb mo hmo
      · simp only [f₂, if_neg hb]; rfl)
  rw [sum_prod_restrict S (minorsP F col m) hcols
    (fun b mo => B.nabVal F h w0 (k * p) (ev (n := 1) ![B.actK F a] (f b) * FB.toK F ω ^ k) (fun l i => (e l i : F))
      (MvPolynomial.monomial mo 1))
    (fun b mo => B.nabVal F h w0 k (f₂ b) u' (MvPolynomial.monomial mo 1))
    (fun mo hmo b hb => by
      beta_reduce
      rw [mul_comm k p, nabVal_pullback_monomial R d O F B h hh w0 a p k ω hω _ _ (fun l => (τ l.1 a : F)) he,
        nabVal_smul_dir]
      simp only [f₂, if_pos hb]
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      by_cases hl : Z l.1
      · simp only [sc, dif_pos hl, IsUnit.unit_spec]
      · have : colM mo b l = 0 := by
          by_contra hx
          exact hl (minorMonomial_support col m Z hm hmo l b hx).1
        rw [this, pow_zero, pow_zero])
    (fun b hb => by
      beta_reduce
      have h0 : ∀ l, al (l, b) = 0 := fun l => by
        by_contra hx
        exact hb (hcols al hsup l b hx)
      rw [nabVal_zero _ h hh]
      simp only [f₂, if_neg hb, g, h0, pow_zero, Finset.prod_const_one, map_one]), key, Finset.prod_const_one, one_mul]
  refine Finset.prod_induction _ (fun x => v x = 0) (fun x x' hx hx' => by rw [v.map_mul, hx, hx', add_zero])
    v.map_one fun x _ => val_factorial v hp' hp (lt_of_le_of_lt (Finsupp.le_degree x al) (hdeg ▸ hD))
end GlobalTheory.DepthBound
