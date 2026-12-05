-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Down.inclusion_w_real_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:21:11.294123+00:00
-- url     : https://prove2.me/submissions/ddebc305-a6fc-4a7a-8358-3cc0d9484922

import Definitions.hex_82.hex_78.Def_Formalism_PieriBlockIdeals_StatementDown
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
import Definitions.hex_32.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ColumnsPieriSkeleton
import Definitions.hex_ea.hex_40.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealOfSkeleton
import Definitions.hex_1b.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_IrreducibleGeneration
import Definitions.hex_0a.hex_77.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsLinkage
import Theorems.hex_0d.hex_38.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_of_weight_holds
import Theorems.hex_aa.hex_2a.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_skeleton_third_form_holds
import Theorems.hex_51.hex_fa.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_span_holds
import Theorems.hex_1b.hex_e0.Thm_Formalism_CohomologicalDescent_ColumnMinorsFromPieri_columns_real_of_pieri_real
import Theorems.hex_0b.hex_6a.Thm_Formalism_CohomologicalDescent_LD_ld_blockWt_anti
import Theorems.hex_bd.hex_6e.Thm_Formalism_CohomologicalDescent_LP_pieri_generated
import Theorems.hex_0f.hex_ae.Thm_Formalism_CohomologicalDescent_LPR_irreducible_generation
import Theorems.hex_49.hex_ac.Thm_Formalism_CohomologicalDescent_LPR_real_form_finite
import Theorems.hex_f3.hex_4f.Thm_Formalism_CohomologicalDescent_LPR_real_form_modular
import Theorems.hex_39.hex_82.Thm_Formalism_CohomologicalDescent_LPR_real_highest_weight
import Theorems.hex_ea.hex_a5.Thm_Formalism_CohomologicalDescent_LR_coefficient_word
import Theorems.hex_1b.hex_e9.Thm_Formalism_CohomologicalDescent_LR_concl
import Theorems.hex_3c.hex_1b.Thm_Formalism_CohomologicalDescent_LR_delL_stable
import Theorems.hex_06.hex_4c.Thm_Formalism_CohomologicalDescent_LR_der_comm
import Theorems.hex_e1.hex_29.Thm_Formalism_CohomologicalDescent_LR_dominant_xi
import Theorems.hex_41.hex_2b.Thm_Formalism_CohomologicalDescent_LR_dual_int_loc
import Theorems.hex_05.hex_3e.Thm_Formalism_CohomologicalDescent_LR_fock_word
import Theorems.hex_62.hex_4f.Thm_Formalism_CohomologicalDescent_LR_formB_apply
import Theorems.hex_90.hex_27.Thm_Formalism_CohomologicalDescent_LR_hwV_mem
import Theorems.hex_a9.hex_65.Thm_Formalism_CohomologicalDescent_LR_hw_norm_pos
import Theorems.hex_0f.hex_37.Thm_Formalism_CohomologicalDescent_LR_hw_rowHom
import Theorems.hex_7e.hex_29.Thm_Formalism_CohomologicalDescent_LR_le_locSpan
import Theorems.hex_d8.hex_f3.Thm_Formalism_CohomologicalDescent_LR_levZ_sub
import Theorems.hex_0b.hex_ac.Thm_Formalism_CohomologicalDescent_LR_liftWeyl
import Theorems.hex_ea.hex_7c.Thm_Formalism_CohomologicalDescent_LR_lower_triangular_integral
import Theorems.hex_08.hex_75.Thm_Formalism_CohomologicalDescent_LR_lrc_intQ_apply
import Theorems.hex_2c.hex_b8.Thm_Formalism_CohomologicalDescent_LR_lrj_hom_of_smul
import Theorems.hex_c4.hex_d6.Thm_Formalism_CohomologicalDescent_LR_lrj_transpose_lift
import Theorems.hex_16.hex_42.Thm_Formalism_CohomologicalDescent_LR_mem_MW
import Theorems.hex_70.hex_d7.Thm_Formalism_CohomologicalDescent_LR_mem_dual
import Theorems.hex_0b.hex_a0.Thm_Formalism_CohomologicalDescent_LR_mem_locSpan
import Theorems.hex_2e.hex_e9.Thm_Formalism_CohomologicalDescent_LR_mem_one_iff
import Theorems.hex_c6.hex_58.Thm_Formalism_CohomologicalDescent_LR_mem_wt
import Theorems.hex_60.hex_6b.Thm_Formalism_CohomologicalDescent_LR_real_contragredient
import Theorems.hex_52.hex_dc.Thm_Formalism_CohomologicalDescent_LR_real_generated
import Theorems.hex_ec.hex_5a.Thm_Formalism_CohomologicalDescent_LR_real_nondegenerate
import Theorems.hex_2c.hex_b4.Thm_Formalism_CohomologicalDescent_LR_real_weight
import Theorems.hex_91.hex_46.Thm_Formalism_CohomologicalDescent_LR_res_applyWord
import Theorems.hex_e6.hex_cc.Thm_Formalism_CohomologicalDescent_LR_res_eval_id
import Theorems.hex_a7.hex_95.Thm_Formalism_CohomologicalDescent_LR_res_hw
import Theorems.hex_7d.hex_93.Thm_Formalism_CohomologicalDescent_LR_res_mem
import Theorems.hex_c5.hex_0a.Thm_Formalism_CohomologicalDescent_LR_res_rowDiv
import Theorems.hex_0f.hex_ea.Thm_Formalism_CohomologicalDescent_LR_res_rowHom
import Theorems.hex_b1.hex_57.Thm_Formalism_CohomologicalDescent_LR_rowDiv_one
import Theorems.hex_43.hex_43.Thm_Formalism_CohomologicalDescent_LR_top_of_stable
import Theorems.hex_84.hex_bf.Thm_Formalism_CohomologicalDescent_LR_wt_extract
import Theorems.hex_55.hex_e0.Thm_Formalism_CohomologicalDescent_LR_wt_of_hom
import Theorems.hex_c6.hex_1a.Thm_Formalism_CohomologicalDescent_LR_xiOf_depth2
import Theorems.hex_18.hex_b8.Thm_Formalism_CohomologicalDescent_LR_zl_unit
import Theorems.hex_f8.hex_48.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_inclusion_w_real_holds
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
end Formalism.CohomologicalDescent.LR
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
end Formalism.CohomologicalDescent.LR
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
end Formalism.CohomologicalDescent.LR
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
end Formalism.CohomologicalDescent.LR
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
theorem real_irreducible : RealIrred := by
  intro p q w lam2 ha hb Z hZ hst hne h hh
  have hanti := LD.ld_blockWt_anti p q w lam2 ha hb
  let SZ : HidaSetting ℚ (VQ p q w lam2) (Fin p) (Fin q) :=
    { E := EV p q w lam2
      comm := EV_comm p q w lam2
      W := Z
      w := (w : ℚ)
      kill := fun α a u hu => ((mem_orthogonal_frame_iff p q w lam2 u).1 (hZ hu)).1 α a
      scal := fun α β u hu => ((mem_orthogonal_frame_iff p q w lam2 u).1 (hZ hu)).2 α β
      stab := hst }
  have hgen : Generated SZ := by
    intro U hW hU
    refine top_of_stable p q w lam2 ha hb U hU ?_
    intro h0
    apply hne
    rw [eq_bot_iff, ← h0]
    exact hW
  have hwt : h ∈ SZ.wt fun a => (LD.blockWt p q w lam2 (idx p q a) : ℤ) := by
    have := (real_weight p q w lam2 h (LD.blockWt p q w lam2)).1 (by rw [hh]; exact hw_rowHom _ hanti)
    exact this
  have hsum : ∑ α : Fin p, ((LD.blockWt p q w lam2 (idx p q (Sum.inl α)) : ℕ) : ℤ) + ((0 : ℕ) : ℤ) =
      (Fintype.card (Fin p) : ℤ) * (w : ℤ) := by
    have hval : ∀ γ : Fin p, LD.blockWt p q w lam2 (idx p q (Sum.inl γ)) = w := fun γ => Fin.append_left _ _ γ
    simp [hval]
  have h1 := depth_of_weight_holds ℚ (VQ p q w lam2) (Fin p) (Fin q) SZ w 0 rfl hgen _ h hwt hsum
  rw [(depth_span_holds ℚ (VQ p q w lam2) (Fin p) (Fin q) SZ).1] at h1
  exact h1
end Formalism.CohomologicalDescent.LR
end
end
section
open MvPolynomial
namespace Formalism.CohomologicalDescent.LPR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample Formalism.CohomologicalDescent.LP Formalism.CohomologicalDescent.LR
theorem real_form_generation : RealGen := by
  intro p q w lam2 ha hb S hS hall
  have : FiniteDimensional ℚ (VQ p q w lam2) := real_form_finite _ _ _
  let h : (rationalBlockModuleSetting p q w lam2).W := ⟨hwV p q w lam2 ha hb, hwV_mem p q w lam2 ha hb⟩
  obtain ⟨hne, hhw⟩ := real_highest_weight p q w lam2 ha hb h rfl
  refine irreducible_generation ℚ _ q _ _ (real_form_modular p q w lam2) h hne ?_ S hS (hall h hhw)
  intro Z hZ hZne
  have h1 := real_irreducible p q w lam2 ha hb (Z.map (rationalBlockModuleSetting p q w lam2).W.subtype) ?_ ?_ ?_ (hwV p q w lam2 ha hb) rfl
  · obtain ⟨y, hy, hyh⟩ := h1
    have : y = h := Subtype.ext hyh
    rwa [← this]
  · rintro _ ⟨y, _, rfl⟩
    exact y.2
  · rintro b b' _ ⟨y, hy, rfl⟩
    exact ⟨(rationalBlockModuleSetting p q w lam2).EW b b' y, hZ b b' y hy, rfl⟩
  · intro h0
    apply hZne
    rw [eq_bot_iff]
    intro y hy
    have : ((rationalBlockModuleSetting p q w lam2).W.subtype y) ∈ Z.map (rationalBlockModuleSetting p q w lam2).W.subtype := ⟨y, hy, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    exact Subtype.ext this
end Formalism.CohomologicalDescent.LPR
end
section
open MvPolynomial
namespace Formalism.CohomologicalDescent.LPR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample Formalism.CohomologicalDescent.LP Formalism.CohomologicalDescent.LR
theorem pieri_real_form : PieriReal := by
  intro p q w lam2 ha hb n
  have : FiniteDimensional ℚ (VQ p q w lam2) := real_form_finite _ _ _
  exact pieri_generated ℚ (Fin p) _ q _ _ lam2 (real_form_modular p q w lam2) (real_form_generation p q w lam2 ha hb) n
end Formalism.CohomologicalDescent.LPR
end
section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility
end Formalism.CohomologicalDescent.LR
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
end Formalism.CohomologicalDescent.LR
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
theorem resInj (p q w : ℕ) (lam2 : Fin q → ℕ) (ha : Antitone lam2) (hb : ∀ b, lam2 b ≤ w)
    (z : VQ p q w lam2) (hz : z ∈ W0 p q w lam2)
    (h0 : res ℚ p q (z : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) = 0) : z = 0 := by
  let Z : Submodule ℚ (VQ p q w lam2) :=
    W0 p q w lam2 ⊓ LinearMap.ker ((res ℚ p q).toLinearMap.comp
      (dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2)).subtype)
  have hst : ∀ b b' : Fin q, ∀ u ∈ Z, EV p q w lam2 (Sum.inr b) (Sum.inr b') u ∈ Z := by
    rintro b b' u ⟨huW, huk⟩
    have huk' : res ℚ p q (u : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) = 0 := huk
    refine ⟨w_zero_stable_right_block p q w lam2 b b' u huW, ?_⟩
    show res ℚ p q ((EV p q w lam2 (Sum.inr b) (Sum.inr b') u : VQ p q w lam2) :
      MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) = 0
    rw [EV_coe]
    show res ℚ p q (der (p + q) (p + q) (Fin.natAdd p b) (Fin.natAdd p b') u) = 0
    rw [← rowDiv_one, res_rowDiv, huk']
    simp [rowDiv]
  by_contra hne
  have hZ : Z ≠ ⊥ := by
    intro hb0
    have : z ∈ Z := ⟨hz, h0⟩
    rw [hb0, Submodule.mem_bot] at this
    exact hne this
  have hh := real_irreducible p q w lam2 ha hb Z inf_le_left hst hZ (hwV p q w lam2 ha hb) rfl
  have : res ℚ p q (hw ℚ le_rfl (LD.blockWt p q w lam2)) = 0 := hh.2
  rw [res_hw p q w lam2 ha hb] at this
  exact hwNe ℚ q q le_rfl lam2 this
end Formalism.CohomologicalDescent.LR
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
theorem expL_real (hC : CoeffWord) (l : ℕ) (hl : l.Prime) (p q w : ℕ) (lam2 : Fin q → ℕ) (ha : Antitone lam2)
    (hb : ∀ b, lam2 b ≤ w) (ξ : Fin (p + q) → ℤ) (i' : ℤ) (eL : ℕ)
    (heL : ∀ μ2 : Fin q → ℕ, LD.depth2 ξ (LD.blockWt p q w lam2) (LD.blockWt p q w μ2) ≤ i' →
      LD.ExpLe l q lam2 μ2 eL) :
    ∀ κ, xiOf ξ (lamOf p q w lam2 - κ) ≤ i' →
      ∀ u ∈ NablaL (rationalBlockModuleSetting p q w lam2) (formB p q w lam2) (DelLR l hl p q w lam2),
      ((u : VQ p q w lam2)) ∈ (rationalBlockModuleSetting p q w lam2).wt κ → ((l : Zl l) ^ eL) • u ∈ DelLR l hl p q w lam2 := by
  intro κ hκ u hu hwt
  have hanti := LD.ld_blockWt_anti p q w lam2 ha hb
  by_cases hu0 : u = 0
  · rw [hu0, smul_zero]; exact Submodule.zero_mem _
  have hu0' : (u : VQ p q w lam2) ≠ 0 := fun h => hu0 (Subtype.ext h)
  obtain ⟨μN, hμN, rfl⟩ := wt_extract p q w lam2 _ hu0' κ hwt
  have huW : (u : VQ p q w lam2) ∈ W0 p q w lam2 := u.2
  have hfirst : ∀ α : Fin p, μN (Fin.castAdd q α) = w := by
    intro α
    have h1 := ((mem_orthogonal_frame_iff p q w lam2 _).1 huW).2 α α
    have h2 := ((mem_wt p q w lam2 _ _).1 hwt) (Sum.inl α)
    rw [if_pos rfl, h2] at h1
    have h3 := smul_left_injective ℚ hu0' h1
    exact_mod_cast h3
  let μ2 : Fin q → ℕ := fun b => μN (Fin.natAdd p b)
  have hblock : LD.blockWt p q w μ2 = μN := by
    funext a
    refine Fin.addCases (fun α => ?_) (fun b => ?_) a
    · rw [LD.blockWt, Fin.append_left, hfirst]
    · rw [LD.blockWt, Fin.append_right]
  have hd : LD.depth2 ξ (LD.blockWt p q w lam2) (LD.blockWt p q w μ2) ≤ i' := by
    rw [hblock]
    calc LD.depth2 ξ (LD.blockWt p q w lam2) μN = _ := (xiOf_depth2 ξ (LD.blockWt p q w lam2) μN).symm
      _ ≤ i' := hκ
  set f : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ :=
    ((u : VQ p q w lam2) : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) with hf
  have hfN : f ∈ dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2) := (u : VQ p q w lam2).2
  have hg := res_mem ℚ p q w lam2 f hfN
  have hω : ∀ ω : List (Fin q × Fin q × ℕ), eval (idFrame ℚ q q) (applyWord ℚ ω (res ℚ p q f)) ∈ Zl l := by
    intro ω
    obtain ⟨y, hy⟩ := levZ_sub p q w lam2 ha hb _ (Submodule.subset_span ⟨transposeWord ω, rfl⟩)
    have hyD : y ∈ DelLR l hl p q w lam2 := le_locSpan _ _ _ ((mem_MW p q w lam2 y).2 (by
      rw [hy]; exact Submodule.subset_span ⟨transposeWord ω, rfl⟩))
    have h1 := hu y hyD
    rw [mem_one_iff] at h1
    have e1 : (formB p q w lam2).restrict (rationalBlockModuleSetting p q w lam2).W u y =
        formB p q w lam2 (u : VQ p q w lam2) (y : VQ p q w lam2) := rfl
    rw [e1, formB_apply, hy, fock_word _ _ hanti _ hfN, lrj_transpose_lift,
      mul_div_assoc, div_self (ne_of_gt (hw_norm_pos _)), mul_one, ← res_eval_id ℚ p q, res_applyWord] at h1
    exact h1
  obtain ⟨m, hm, g', hg', hmg⟩ := dual_int_loc hC lower_triangular_integral l hl q lam2 _ hg hω
  have hg'h : IsWeightedHomogeneous (rowW q q) g' μ2 :=
    lrj_hom_of_smul _ g' _ m μ2 (res_rowHom ℚ p q μN f hμN) (by rw [hmg, lrc_intQ_apply])
  obtain ⟨m', hm', hy'⟩ := heL μ2 hd g' ⟨hg', hg'h⟩
  obtain ⟨d, hdL, hdres⟩ := liftWeyl p q w lam2 ha hb _ hy'
  obtain ⟨yd, hyd⟩ := levZ_sub p q w lam2 ha hb d hdL
  set c : ℤ := m' * (l : ℤ) ^ eL * m with hc
  let zW : (rationalBlockModuleSetting p q w lam2).W := (c : ℚ) • u - yd
  have hz : (zW : VQ p q w lam2) = 0 := by
    refine resInj p q w lam2 ha hb _ zW.2 ?_
    show res ℚ p q ((((c : ℚ) • u - yd : (rationalBlockModuleSetting p q w lam2).W) : VQ p q w lam2) : MvPolynomial _ ℚ) = 0
    simp only [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul]
    rw [hyd, hdres, map_zsmul, ← hmg, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, sub_eq_zero, hc]
    congr 1
    push_cast
    ring
  have hz2 : zW = 0 := Subtype.ext hz
  have hcu : (c : ℚ) • u = yd := sub_eq_zero.mp hz2
  rw [DelLR, mem_locSpan]
  refine ⟨m' * m, ?_, ?_⟩
  · intro h
    rcases (Nat.prime_iff_prime_int.mp hl).dvd_or_dvd h with h | h
    · exact hm' h
    · exact hm h
  · rw [← Int.cast_smul_eq_zsmul ℚ, lrc_smul_def, smul_smul]
    have hsc : ((m' * m : ℤ) : ℚ) * (((l : Zl l) ^ eL : Zl l) : ℚ) = (c : ℚ) := by
      simp [hc]
      ring
    rw [hsc, hcu]
    exact (mem_MW p q w lam2 yd).2 (by rw [hyd]; exact hdL)
end Formalism.CohomologicalDescent.LR
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
theorem real_of_skeleton : RealOfSkeleton := by
  intro hC _hL hP hCol l p q w lam2 ξ hl ha hb hξ i' eL heL i μ hd hd2 x hx
  obtain ⟨hxN, hxμ⟩ := hx
  rw [SetLike.mem_coe, mem_weightedHomogeneousSubmodule] at hxμ
  have hx' : intQ _ _ x ∈ dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2) := by
    rw [lrc_intQ_apply]
    exact dualWeylMap ℤ ℚ (Int.castRingHom ℚ) _ _ _ x hxN
  have inputs : LemmaDInputs3 (rationalBlockModuleSetting p q w lam2) (formB p q w lam2) i w lam2 (DelLR l hl p q w lam2)
      (xiOf ξ) (lamOf p q w lam2) (l : Zl l) eL i' :=
    { scalar := rfl
      le_w := hb
      contra := real_contragredient p q w lam2
      generated := real_generated p q w lam2 ha hb
      nondeg := real_nondegenerate p q w lam2
      stable := delL_stable l hl p q w lam2
      pieri := hP p q w lam2 ha hb i
      columns := fun tau htau => hCol p q w lam2 ha hb i tau (by simpa using htau)
      dominant := dominant_xi ξ hξ
      expL := expL_real hC l hl p q w lam2 ha hb ξ i' eL heL }
  have hdep : ∑ α : Fin p, (fun a => ((μ (idx p q a) : ℕ) : ℤ)) (Sum.inl α) + (i : ℤ) =
      (Fintype.card (Fin p) : ℤ) * (w : ℤ) := by
    simp only [Fintype.card_fin]
    have := hd
    unfold LD.IsDepth at this
    exact_mod_cast this
  have hxi : xiOf ξ (lamOf p q w lam2 - fun a => ((μ (idx p q a) : ℕ) : ℤ)) ≤ i' :=
    calc xiOf ξ (lamOf p q w lam2 - fun a => ((μ (idx p q a) : ℕ) : ℤ)) = LD.depth2 ξ (LD.blockWt p q w lam2) μ :=
          xiOf_depth2 ξ _ μ
      _ ≤ i' := hd2
  have h := depth_skeleton_third_form_holds (Zl l) ℚ (VQ p q w lam2) (Fin p) q (rationalBlockModuleSetting p q w lam2) (formB p q w lam2) i w
    lam2 (DelLR l hl p q w lam2) (xiOf ξ) (lamOf p q w lam2) l eL i' hl (zl_unit hl) inputs
    (fun a => ((μ (idx p q a) : ℕ) : ℤ)) hdep hxi ⟨intQ _ _ x, hx'⟩ (mem_dual l hl p q w lam2 ha hb x hxN hx')
    (wt_of_hom p q w lam2 x hx' μ hxμ)
  rw [Fintype.card_fin] at h
  exact concl l hl p q w lam2 x hx' _ h.1
end Formalism.CohomologicalDescent.LR
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
theorem real_of_pieri : RealOfPieri :=
  fun hP hCol => real_of_skeleton coefficient_word lower_triangular_integral hP hCol
end Formalism.CohomologicalDescent.LR
end
end
section
namespace Formalism.CohomologicalDescent.Down
theorem hG : LD.LemmaDGraded :=
  LR.real_of_pieri LPR.pieri_real_form (ColumnMinorsFromPieri.columns_real_of_pieri_real LPR.pieri_real_form)
end Formalism.CohomologicalDescent.Down
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Down
theorem solution : InclWReal := by
  exact ShortWeightBounds.inclusion_w_real_holds hG
