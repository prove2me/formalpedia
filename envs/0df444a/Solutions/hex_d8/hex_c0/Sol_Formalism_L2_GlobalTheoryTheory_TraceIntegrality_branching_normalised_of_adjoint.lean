-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_normalised_of_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:39:54.04519+00:00
-- url     : https://prove2.me/submissions/4338903d-f6fe-4b98-926c-303f27c0728b

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_cb.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_natW_anti
import Theorems.hex_5f.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_lamZ_lamNat
import Theorems.hex_d8.hex_81.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sgNat_cast
import Theorems.hex_92.hex_c6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_interlace_nat
import Theorems.hex_63.hex_92.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sgNat_eq
import Theorems.hex_6c.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_twist_facts
import Theorems.hex_cd.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_weylProd_eq_dimV
import Theorems.hex_ac.hex_3b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sqAct_smul
import Theorems.hex_09.hex_0d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_delSq_fd
import Theorems.hex_8f.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_adj_equiv
import Theorems.hex_c6.hex_ba.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fock_hw_pos
import Theorems.hex_69.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_adj_norm
import Theorems.hex_33.hex_63.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_adj_ne
import Theorems.hex_0d.hex_39.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branchingDegree_eq_sum
import Theorems.hex_f1.hex_24.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_exp_eq_pow
import Theorems.hex_c2.hex_31.Thm_Formalism_BranchingDeterminantCap_branch_map_formula
import Theorems.hex_11.hex_9d.Thm_Formalism_BranchingDeterminantCap_xi_norm_bound
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_31.hex_8e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_colEmb_inj
import Theorems.hex_73.hex_9b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_dimV_pos
import Theorems.hex_91.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockF_rename
import Theorems.hex_c7.hex_d4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fock_adjoint_exists
import Theorems.hex_9d.hex_af.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fock_self_eq_re
import Theorems.hex_9b.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_hw_rename
import Theorems.hex_e6.hex_07.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_natW_last
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (hInt : AdjointIntegrality) : BranchingIntegralNormalised := by
  intro n lt sg h0 hI T hT G hG
  have hInter := interlace_nat lt sg h0 hI
  obtain ⟨io, hio1, hio2, hio3, hio4⟩ := Formalism.BranchingDeterminantCap.branch_map_formula ℂ n (lamNat lt) (sgNat sg) hInter
  set V := delSq ℂ n sg with hV
  obtain ⟨tw1, -, -⟩ := twist_facts lt sg h0 hI
  have hmem : ∀ v ∈ V, dpow n sg.detShift.toNat * v ∈ dualWeyl ℂ n n (sgNat sg) := fun v hv =>
    Formalism.GradedWeylDivisibility.weylLeDual ℂ n n le_rfl _ (fun a b h => by
      rw [sgNat_eq lt sg h0 hI]; exact Nat.add_le_add_right (natW_anti sg h) _) (tw1 v hv)
  haveI : FiniteDimensional ℂ V := delSq_fd sg
  let tw : V →ₗ[ℂ] ↥(dualWeyl ℂ n n (sgNat sg)) :=
    LinearMap.codRestrict _ ((LinearMap.mulLeft ℂ (dpow n sg.detShift.toNat)).comp V.subtype) (fun v => hmem v v.2)
  let jl : V →ₗ[ℂ] MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ :=
    (rename (colEmb (n + 1) n) : MvPolynomial (Fin (n + 1) × Fin n) ℂ →ₐ[ℂ] _).toLinearMap ∘ₗ io ∘ₗ tw
  obtain ⟨P0, hP0V, hP0'⟩ := fock_adjoint_exists V jl
  have hP0 : ∀ F v (hv : v ∈ delSq ℂ n sg) (hy : dpow n sg.detShift.toNat * v ∈ dualWeyl ℂ n n (sgNat sg)),
      fockF (P0 F) v = fockF F (rename (colEmb (n + 1) n) (io ⟨_, hy⟩)) := fun F v hv hy => hP0' F ⟨v, hv⟩

  have hr : ∀ {σ : Type} (f : MvPolynomial σ ℂ), fockF f f = (((fockF f f).re : ℝ) : ℂ) :=
    fun f => fock_self_eq_re f
  set hsr := (fockF (extremal ℂ n sg) (extremal ℂ n sg)).re with hhsr
  set hlr := (fockF (extremal ℂ (n + 1) lt) (extremal ℂ (n + 1) lt)).re with hhlr
  have hs0 : 0 < hsr := fock_hw_pos le_rfl _
  have hl0 : 0 < hlr := fock_hw_pos le_rfl _
  have hlr_eq : hlr = (fockF (hw ℂ (Nat.le_succ n) (lamNat lt)) (hw ℂ (Nat.le_succ n) (lamNat lt))).re := by
    rw [hhlr]
    unfold extremal
    rw [hw_rename ℂ lt.natW (natW_last lt), fockF_rename _ (colEmb_inj _ _)]
    rfl
  set α : ℂ := ((hsr / hlr : ℝ) : ℂ) with hα
  have hsC : fockF (extremal ℂ n sg) (extremal ℂ n sg) = (hsr : ℂ) := hr _
  have hlC : fockF (extremal ℂ (n + 1) lt) (extremal ℂ (n + 1) lt) = (hlr : ℂ) := hr _
  have hsne : (hsr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hlne : (hlr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl0.ne'
  have hadjN : ∀ F v (hv : v ∈ delSq ℂ n sg) (hy : dpow n sg.detShift.toNat * v ∈ dualWeyl ℂ n n (sgNat sg)),
      normFock sg ((α • P0) F) v = normFock lt F (rename (colEmb (n + 1) n) (io ⟨_, hy⟩)) := by
    intro F v hv hy
    unfold normFock
    rw [LinearMap.smul_apply, fockF_smul_left', hP0 F v hv hy, hsC, hlC, hα, Complex.ofReal_div]
    field_simp
  refine ⟨α • P0, fun f _ => Submodule.smul_mem _ _ (hP0V f), ?_, ?_, ?_, ?_⟩
  ·
    obtain ⟨F, hF, hne⟩ := adj_ne lt sg h0 hI io hio1 hio3 P0 hP0
    refine ⟨F, hF, ?_⟩
    rw [LinearMap.smul_apply]
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hs0 hl0).ne') hne
  ·
    exact hInt n lt sg h0 hI io hio1 hio2 hio3 hio4 (α • P0) (fun f => Submodule.smul_mem _ _ (hP0V f)) hadjN
  ·
    intro g H hH f _
    rw [LinearMap.smul_apply, LinearMap.smul_apply, adj_equiv lt sg h0 hI io hio2 P0 hP0V hP0 g H hH f,
      sqAct_smul]
  ·
    intro f _
    have hb := adj_norm lt sg h0 hI T hT G hG io hio2 hio3 hio4 P0 hP0V hP0 f
    have hxi := Formalism.BranchingDeterminantCap.xi_norm_bound n (lamNat lt) (sgNat sg) hInter
    rw [weylProd_eq_dimV, lamZ_lamNat lt h0, ← hlr_eq] at hxi
    set p := (fockF (P0 f) (P0 f)).re
    set s := (fockF (sqAct ℂ (n + 1) lt G f) (sqAct ℂ (n + 1) lt G f)).re
    set x := (fockF (Formalism.BranchingDeterminantCap.xiB ℂ (lamNat lt) (sgNat sg)) (Formalism.BranchingDeterminantCap.xiB ℂ (lamNat lt) (sgNat sg))).re
    set t2 := (1 / Real.sqrt T) ^ (2 * ∑ i, (lamNat lt i - sgNat sg i))
    have hcc : Formalism.BranchingDeterminantCap.cCap (Formalism.BranchingDeterminantCap.lamZ (lamNat lt)) (fun i => (sgNat sg i : ℤ)) = Formalism.BranchingDeterminantCap.cCap lt.w sg.w := by
      rw [lamZ_lamNat lt h0, sgNat_cast lt sg h0 hI]
    rw [hcc] at hb
    set cc := (((Formalism.BranchingDeterminantCap.cCap lt.w sg.w : ℤ) : ℝ)) ^ 2
    have hs_eq : (fockF (hw ℂ le_rfl sg.natW) (hw ℂ le_rfl sg.natW)).re = hsr := rfl
    rw [hs_eq] at hb

    have hL : (normFock sg ((α • P0) f) ((α • P0) f)).re = (hsr / hlr) ^ 2 * p / hsr := by
      unfold normFock
      rw [LinearMap.smul_apply, fockF_smul_left', fockF_smul_right_eq_star_mul, hr (P0 f), hsC, hα, Complex.star_def,
        Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
      ring

    have hR : normTil lt G f = s / hlr := by
      unfold normTil normFock
      rw [hr (sqAct ℂ (n + 1) lt G f), hlC, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hL, hR, branchingDegree_eq_sum lt sg h0 hI, exp_eq_pow T _ hT]
    have hx0 : 0 ≤ x := fock_self_re_nonneg _
    have hs0' : 0 ≤ s := fock_self_re_nonneg _
    have ht0 : 0 ≤ t2 := by positivity
    have hcc0 : 0 ≤ cc := by positivity
    have hdim := dimV_pos lt

    have h1 : (hsr / hlr) ^ 2 * p / hsr ≤ t2 * cc * x * s / hlr ^ 2 := by
      rw [div_le_div_iff₀ hs0 (by positivity)]
      have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ (hsr / hlr) ^ 2 * hlr ^ 2)
      calc (hsr / hlr) ^ 2 * p * hlr ^ 2 = hsr ^ 2 * p := by field_simp
        _ ≤ hsr ^ 2 * (t2 * cc * x / hsr * s) := by
            apply mul_le_mul_of_nonneg_left hb (by positivity)
        _ = t2 * cc * x * s * hsr := by field_simp
    have h2 : t2 * cc * x * s / hlr ^ 2 ≤ t2 * (cc * dimV lt.w) * (s / hlr) := by
      rw [div_le_iff₀ (by positivity)]
      have : t2 * cc * x * s ≤ t2 * cc * (dimV lt.w * hlr) * s := by
        apply mul_le_mul_of_nonneg_right _ hs0'
        exact mul_le_mul_of_nonneg_left hxi (by positivity)
      calc t2 * cc * x * s ≤ t2 * cc * (dimV lt.w * hlr) * s := this
        _ = t2 * (cc * dimV lt.w) * (s / hlr) * hlr ^ 2 := by field_simp
    exact h1.trans h2
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
