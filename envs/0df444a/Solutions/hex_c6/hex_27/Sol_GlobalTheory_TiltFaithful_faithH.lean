-- Prove2me | solution 1 for GlobalTheory.TiltFaithful.faithH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:35:33.415491+00:00
-- url     : https://prove2.me/submissions/508d94f0-cabf-4a10-a151-079a86090a6f

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerTraceAlmostSurjective
import Definitions.hex_da.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicKernelTiltInvariantsFaithful
import Theorems.hex_1a.hex_fe.Thm_P2M_GlobalTheory_TiltFaithful_exists_reps__0a638bf8abc7
import Theorems.hex_ab.hex_3d.Thm_GlobalTheory_TiltFaithful_reps_mul
import Theorems.hex_c8.hex_2d.Thm_GlobalTheory_TiltFaithful_exists_tilt_near
import Theorems.hex_de.hex_94.Thm_GlobalTheory_TiltFaithful_near_of_tilt
import Theorems.hex_21.hex_0c.Thm_GlobalTheory_TiltFaithful_fixed_of_near
import Theorems.hex_67.hex_1b.Thm_GlobalTheory_Cyc_TraceTilt_approx_root
import Theorems.hex_84.hex_aa.Thm_GlobalTheory_Cyc_TraceTilt_exists_near_one
import Theorems.hex_8b.hex_73.Thm_GlobalTheory_Cyc_TraceTilt_mem_OC
import Theorems.hex_1e.hex_3f.Thm_GlobalTheory_Cyc_TraceTilt_sum_shift
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_Cyc_cyc_basic
import Theorems.hex_44.hex_9d.Thm_GlobalTheory_Cyc_trace_almost_onto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc GlobalTheory.Cyc.TraceTilt
open GlobalTheory GlobalTheory.TiltFaithful
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.TiltFaithful
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), FaithH AI := by
  intro l _ P AI L g hg hfix
  have hp : l.Prime := Fact.out
  have hl : (1 : ℝ) < l := by exact_mod_cast hp.one_lt
  have hn : ∀ (g : GQ l) (x : Om l), ‖g x‖ = ‖x‖ := fun g x => by
    rw [← PadicComplex.norm_extends l, ← AI.actC_ext, AI.actC_norm, PadicComplex.norm_extends]
  let K : FinExt l := ⟨⊥, inferInstance⟩
  have hH : ∀ h : GQ l, h ∈ Hinf K ↔ P.χQ h = 1 := fun h =>
    ((cyc_basic l P.χQ P.χQ_cyc).2.2 K h (by
      have : K0 K = ⊥ := bot_inf_eq _
      rw [this, IntermediateField.fixingSubgroup_bot]; trivial)).2
  haveI : FiniteDimensional ℚ_[l] L.1 := L.2
  let E : IntermediateField ℚ_[l] (Om l) := IntermediateField.normalClosure ℚ_[l] L.1 (Om l)
  have hLE : L.1 ≤ E := IntermediateField.le_normalClosure _
  haveI : FiniteDimensional ℚ_[l] E := inferInstance
  haveI : Normal ℚ_[l] E := inferInstance
  haveI : E.fixingSubgroup.FiniteIndex := by
    haveI := Subgroup.quotient_finite_of_isOpen E.fixingSubgroup E.fixingSubgroup_isOpen
    exact Subgroup.finiteIndex_of_finite_quotient
  have hsup : (Kinf K ⊔ E).fixingSubgroup = Hinf K ⊓ E.fixingSubgroup :=
    IntermediateField.fixingSubgroup_sup
  have hst : ∀ h ∈ Hinf K, ∀ x ∈ Kinf K ⊔ E, h x ∈ Kinf K ⊔ E := by
    intro h hh
    have : Kinf K ⊔ E ≤ (Kinf K ⊔ E).comap (h : Om l →ₐ[ℚ_[l]] Om l) := by
      refine sup_le (fun x hx => ?_) (fun x hx => ?_)
      · change h x ∈ Kinf K ⊔ E
        rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hh x hx]
        exact (le_sup_left : Kinf K ≤ Kinf K ⊔ E) hx
      · change h x ∈ Kinf K ⊔ E
        have h1 := AlgEquiv.restrictNormal_commutes h E ⟨x, hx⟩
        have h2 : h x ∈ E := by
          have : h x = (h.restrictNormal E ⟨x, hx⟩ : E) := h1.symm
          rw [this]; exact Subtype.property _
        exact (le_sup_right : E ≤ Kinf K ⊔ E) h2
    exact fun x hx => this hx
  set N := (Kinf K ⊔ E).fixingSubgroup with hN
  let A : Subgroup (GQ l) := Hinf K ⊓ GK L
  let D : Subgroup (GQ l) :=
    { carrier := {d | d ∈ Hinf K ∧ ∀ x : OCb l, (∀ h ∈ A, AI.actT h x = x) → AI.actT d x = x}
      one_mem' := ⟨one_mem _, fun x _ => by rw [map_one]; rfl⟩
      mul_mem' := fun {c d} hc hd => ⟨mul_mem hc.1 hd.1, fun x hx => by
        rw [map_mul AI.actT, RingAut.mul_apply, hd.2 x hx, hc.2 x hx]⟩
      inv_mem' := fun {c} hc => ⟨inv_mem hc.1, fun x hx => by
        conv_lhs => rw [← hc.2 x hx]
        rw [← RingAut.mul_apply, ← map_mul AI.actT, inv_mul_cancel, map_one]; rfl⟩ }
  have hDH : D ≤ Hinf K := fun d hd => hd.1
  have hAD : A ≤ D := fun d hd => ⟨hd.1, fun x hx => hx d hd⟩
  have hNA : N ≤ A := by
    rw [hsup]
    exact inf_le_inf_left _ (IntermediateField.fixingSubgroup_le hLE)
  have hgD : g ∈ D := ⟨(hH g).2 hg, fun x hx => hfix x fun h h1 h2 => hx h ⟨(hH h).2 h2, h1⟩⟩
  obtain ⟨S₁, hS₁⟩ := exists_reps' (Hinf K) D E.fixingSubgroup (hsup ▸ hNA.trans hAD)
  obtain ⟨S₂, hS₂⟩ := exists_reps' D A E.fixingSubgroup
    ((inf_le_inf_right _ hDH).trans (hsup ▸ hNA))
  obtain ⟨T, hT⟩ := exists_reps' A N E.fixingSubgroup
    ((inf_le_inf_right _ (hAD.trans hDH)).trans hsup.ge)
  obtain ⟨R₂, hR₂, hs₂⟩ := reps_mul hAD hNA hS₂ hT
  obtain ⟨R, hR, hs⟩ := reps_mul hDH (hNA.trans hAD) hS₁ hR₂
  obtain ⟨r, hr0, hr1, hroot⟩ := approx_root hn K (Kinf K ⊔ E) R le_sup_left hst hR.1 hR.2
  have hr' : max r (l : ℝ)⁻¹ < 1 := max_lt hr1 (inv_lt_one_of_one_lt₀ hl)
  have hr'0 : 0 ≤ max r (l : ℝ)⁻¹ := le_max_of_le_left hr0
  obtain ⟨a, ha, hra, ha1⟩ := exists_near_one K ((max r (l : ℝ)⁻¹) ^ ((3 : ℕ)⁻¹ : ℝ))
    (Real.rpow_nonneg hr'0 _) (Real.rpow_lt_one hr'0 hr' (by norm_num))
  have hra3 : max r (l : ℝ)⁻¹ ≤ ‖a‖ ^ 3 := by
    rw [← Real.rpow_inv_natCast_pow hr'0 (n := 3) (by norm_num)]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hr'0 _) hra.le 3
  have ha0 : a ≠ 0 := norm_pos_iff.1 ((Real.rpow_nonneg hr'0 _).trans_lt hra)
  obtain ⟨e, heM, he1, he⟩ :=
    trace_almost_onto l K (Kinf K ⊔ E) R le_sup_left hst hR.1 hR.2 a ha ha1
  have heN : ∀ n ∈ N, n e = e := fun n hnN =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hnN e heM
  have key : ∀ b : Om l, ‖b‖ ≤ 1 → (∀ n ∈ N, n b = b) → ∀ d ∈ D,
      ‖d (∑ t ∈ T, t b) - ∑ t ∈ T, t b‖ ≤ ‖a‖ ^ 3 := by
    intro b0 hb01 hb0 d hd
    let X := {c : Om l // ‖c‖ ≤ 1 ∧ ∀ n ∈ N, n c = c}
    have hstep : ∀ b : X, ∃ c : X, ‖c.1 ^ l - b.1‖ ≤ r := fun b => by
      obtain ⟨c, hc, hc'⟩ := hroot b.1 b.2.1 b.2.2
      exact ⟨⟨c, hc⟩, hc'⟩
    choose f hf using hstep
    let b : ℕ → X := fun j => f^[j] ⟨b0, hb01, hb0⟩
    obtain ⟨x, y, hxN, hxy, hy⟩ := exists_tilt_near AI N r hr0 hr1
      (fun j => ⟨((b j).1 : PadicComplex l), (mem_OC _).2 (by
        rw [PadicComplex.norm_extends]; exact (b j).2.1)⟩)
      (fun j n hnL => by
        change AI.actC n ((b j).1 : PadicComplex l) = ((b j).1 : PadicComplex l)
        rw [AI.actC_ext, (b j).2.2 n hnL])
      (fun j => by
        change ‖((b (j + 1)).1 : PadicComplex l) ^ l - ((b j).1 : PadicComplex l)‖ ≤ r
        have h1 := hf (b j)
        rw [← PadicComplex.norm_extends l, PadicComplex.coe_eq, map_sub, map_pow] at h1
        have h2 : b (j + 1) = f (b j) := Function.iterate_succ_apply' f j _
        rw [h2]
        exact h1)
    refine near_of_tilt AI T d x y hxy b0 _ ((le_max_right _ _).trans hra3)
      (le_trans hy ((le_max_left _ _).trans hra3)) (hd.2 _ fun h hh => ?_)
    rw [map_sum]
    have := sum_shift A N T hT.1 hT.2 (fun g => AI.actT g x)
      (fun g v _ hv => by rw [map_mul AI.actT, RingAut.mul_apply, hxN v hv]) h hh
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul AI.actT, RingAut.mul_apply]
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_
  refine fixed_of_near hn D A hAD S₂ hS₂ a (∑ t ∈ T, t e) ha0 ha1
    (fun d hd => (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hDH hd) a ha) ?_ ?_ ?_ y
    (fun n hnA => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hnA.2 y hy) g hgD
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun t _ => by
      rw [hn]; exact he1
  · rw [← he, hs (fun r => r e)]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun s _ => ?_
    rw [← hn s (∑ s ∈ S₂, s (∑ t ∈ T, t e))]
    apply le_of_eq
    congr 1
    rw [hs₂ (fun r => (s * r) e), map_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [map_sum, map_sum]
    rfl
  · intro w hw1 hw d hd
    have h1 := key (e * w) (by
      rw [norm_mul]; exact mul_le_one₀ he1 (norm_nonneg _) hw1)
      (fun n hnN => by rw [map_mul, heN n hnN, hw n (hNA hnN)]) d hd
    have h2 : ∑ t ∈ T, t (e * w) = (∑ t ∈ T, t e) * w := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t ht => by rw [map_mul, hw t (hT.1 t ht)]
    rwa [h2] at h1
end GlobalTheory.TiltFaithful
