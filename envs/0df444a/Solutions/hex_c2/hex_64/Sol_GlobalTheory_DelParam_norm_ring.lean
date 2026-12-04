-- Prove2me | solution 1 for GlobalTheory.DelParam.norm_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:46:02.636062+00:00
-- url     : https://prove2.me/submissions/68aa4915-5f8c-4252-a108-8e4f9f7ef424

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeAndInvariantsGen
import Definitions.hex_1c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValOfPowAssociated
import Theorems.hex_c7.hex_be.Thm_GlobalTheory_DelParam_ring_of_const
import Theorems.hex_cb.hex_ff.Thm_GlobalTheory_DelParam_map_nrm
import Theorems.hex_34.hex_0a.Thm_GlobalTheory_DelParam_nrm_pow
import Theorems.hex_21.hex_fd.Thm_GlobalTheory_DelParam_exists_torsion_resid
import Theorems.hex_3c.hex_bf.Thm_GlobalTheory_DelParam_roots_eq_nrm
import Theorems.hex_44.hex_ec.Thm_GlobalTheory_DelParam_exists_lift_base
import Theorems.hex_cb.hex_5c.Thm_GlobalTheory_DelParam_val_of_pow_associated
import Theorems.hex_c0.hex_86.Thm_GlobalTheory_DelParam_act_root
import Theorems.hex_9c.hex_aa.Thm_GlobalTheory_DelParam_card_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_8b.Thm_GlobalTheory_DelParam_exists_eisenstein
import Theorems.hex_cb.hex_9a.Thm_GlobalTheory_DelParam_free_and_invariants
import Theorems.hex_b7.hex_5f.Thm_GlobalTheory_FinExtIntegers_dvr_complete
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e1.hex_e6.Thm_GlobalTheory_TorsionCard_card_torsion_mul_finrank
import Theorems.hex_18.hex_38.Thm_GlobalTheory_WachTie_piNorm_spec
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.CycFr GlobalTheory.WachTie GlobalTheory.TorsionCard
open GlobalTheory GlobalTheory.DelParam
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (H : LocHW l P) {K LL : FinExt l} (h : Good K 1 LL) (hl : l ≠ 2)
include hl
set_option maxHeartbeats 800000
namespace GlobalTheory.DelParam
theorem _root_.solution (χ : (H.W K 1 LL h).Gam →* ℤ_[l]ˣ)
    (hχ : ∀ g, algebraMap ℤ_[l] ↥(OL LL) (χ g : ℤ_[l]) = ((H.W K 1 LL h).χΓ g : ↥(OL LL)))
    (hk : ∀ x, red l x = 1 → ∃ g, χ g = x) :
    ∃ π' E', Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations (H.W K 1 LL h) (Module.finrank ↥(K0 K) ↥K.1)
      (H.W K 1 LL h).DelF.card π' E' := by
  have hA := exists_eisenstein H h hl _ (piNorm_spec _).1 (piNorm_spec _).2
  have hF := free_and_invariants H h _ (piNorm_spec _).1 (piNorm_spec _).2
  have hs := card_ne_zero H h hl
  have he : 0 < Module.finrank ↥(K0 K) ↥K.1 := Nat.pos_of_ne_zero fun h0 => by
    have hc := card_torsion_mul_finrank P K LL (H.W K 1 LL h) hl h.2.2.1
    have h2l := (Fact.out : l.Prime).two_le
    rw [h0] at hc; omega
  generalize Module.finrank ↥(K0 K) ↥K.1 = e at hA he
  generalize H.W K 1 LL h = W at *
  obtain ⟨E, ϖ, hE, hv, hr, hϖ, hA⟩ := hA
  obtain ⟨_, _, hu⟩ := GlobalTheory.FinExtIntegers.dvr_complete LL
  obtain ⟨r1, r2⟩ := roots_eq_nrm W χ (P.PD_p K) hχ hu E ϖ hE hr hA.2.2.2.2.1
  let f₀ : ↥LL.1 →+* Om l := algebraMap _ _
  let f : ↥(OL LL) →+* Om l := f₀.comp (algebraMap ↥(OL LL) ↥LL.1)
  have hf : Function.Injective f := f₀.injective.comp Subtype.val_injective
  obtain ⟨E₁, hE₁⟩ := exists_lift_base (F := ℚ_[l]) W χ f hf ϖ hϖ r1 r2
  have hχi : Function.Injective χ := fun a b hab =>
    W.χΓ_inj (Units.ext (by rw [← hχ, ← hχ, hab]))
  have hx : f (ϖ ⟨0, he⟩) ∈ K.1 := by
    obtain ⟨ζ, hζ, hτ⟩ := r1 ⟨0, he⟩
    have hz := (hζ.map_of_injective hf).pow_eq_one
    rw [← InfiniteGalois.fixedField_fixingSubgroup K.1, IntermediateField.mem_fixedField_iff]
    intro g hg
    obtain ⟨d, hd, hdg⟩ := exists_torsion_resid W χ hl hχi hk (W.resΓ ⟨g, hg⟩)
    have h1 : g (f ζ) = f ζ ^ resid W χ d := hdg ▸ act_root P K LL W χ hχ ⟨g, hg⟩ _ hz
    rw [hτ, map_nrm, map_nrm, h1, nrm_pow W χ _ hz d hd]
  refine ⟨_, _, ring_of_const W _ (piNorm_spec W).1 hs (piNorm_spec W).2 hF.1 hF.2 E hA ϖ hE
    (fun τ => val_of_pow_associated P LL _ e (hv τ)) E₁ ?_ ⟨_, hx⟩ ?_⟩
  · apply Polynomial.map_injective f₀ f₀.injective
    rw [Polynomial.map_map, Polynomial.map_map, hE, ← hE₁]
    rfl
  · apply (algebraMap ↥K.1 (Om l)).injective
    rw [← Polynomial.aeval_algebraMap_apply, map_zero, ← Polynomial.eval_map_algebraMap, hE₁,
      Polynomial.map_prod, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, he⟩) ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact sub_self _
end GlobalTheory.DelParam
