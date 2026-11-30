-- Prove2me | solution 1 for GlobalTheory.RootEx.UnfoldShape.formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:25:29.894135+00:00
-- url     : https://prove2.me/submissions/64e792d9-4f02-440a-b66f-32ab2cb1399e

import Mathlib
import Definitions.hex_45.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledBasisMemChainLattice
import Definitions.hex_f5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqActStdLat
import Definitions.hex_c7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeStdLatAndAct
import Definitions.hex_5a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeChainLatAndComap
import Definitions.hex_64.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenAndRelIndexNeZero
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRepsOfFg
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StabiliserFiniteCosetsMod
import Definitions.hex_4d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnipotent
import Definitions.hex_fe.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralPeriodicEqMeasureMulSumCosets
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolFreePerLatStdLat
import Definitions.hex_c7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexPerLat
import Definitions.hex_f3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecAuxiliaryBasisVectorSumFinApply
import Theorems.hex_21.hex_57.Thm_GlobalTheory_RootEx_UnfoldShape_relIndex_mul_mulVol
import Theorems.hex_ef.hex_18.Thm_GlobalTheory_RootEx_UnfoldShape_coe_ne_zero
import Theorems.hex_dd.hex_96.Thm_GlobalTheory_RootEx_UnfoldShape_psi_int
import Theorems.hex_61.hex_c9.Thm_GlobalTheory_RootEx_UnfoldShape_smul_mem_Yle
import Theorems.hex_fd.hex_8b.Thm_GlobalTheory_RootEx_UnfoldShape_mulVec_auxiliaryBasisVectorSumFin_apply
import Theorems.hex_74.hex_11.Thm_GlobalTheory_RootEx_UnfoldShape_measurableSet_perLat
import Theorems.hex_21.hex_1c.Thm_GlobalTheory_RootEx_UnfoldShape_volFree_invariant
import Theorems.hex_80.hex_a0.Thm_GlobalTheory_RootEx_UnfoldShape_vol_perLat
import Theorems.hex_8a.hex_22.Thm_GlobalTheory_RootEx_UnfoldShape_col_sub
import Theorems.hex_3a.hex_5a.Thm_GlobalTheory_RootEx_PerIndex_col_add
import Theorems.hex_61.hex_d1.Thm_GlobalTheory_RootEx_UnfoldShape_colMat_smul
import Theorems.hex_be.hex_32.Thm_GlobalTheory_RootEx_UnfoldShape_col_mem_Yle
import Theorems.hex_f3.hex_bb.Thm_GlobalTheory_RootEx_UnfoldShape_col_uncol
import Theorems.hex_02.hex_c2.Thm_GlobalTheory_RootEx_UnfoldShape_integral_periodic_eq_measure_mul_sum_cosets
import Theorems.hex_7f.hex_fd.Thm_GlobalTheory_RootEx_UnfoldShape_mapsInto_basePt
import Theorems.hex_e8.hex_e7.Thm_GlobalTheory_RootEx_UnfoldShape_mapsInto_colMat
import Theorems.hex_3a.hex_42.Thm_GlobalTheory_RootEx_UnfoldShape_mem_chainLat
import Theorems.hex_3b.hex_52.Thm_GlobalTheory_RootEx_UnfoldShape_mem_smul_iff_inv
import Theorems.hex_48.hex_c6.Thm_GlobalTheory_RootEx_UnfoldShape_opE_one_eq_volFree
import Theorems.hex_09.hex_5a.Thm_GlobalTheory_RootEx_UnfoldShape_pt_add
import Theorems.hex_86.hex_38.Thm_GlobalTheory_RootEx_UnfoldShape_pt_eq
import Theorems.hex_d6.hex_22.Thm_GlobalTheory_RootEx_UnfoldShape_scaled_basis_mem_chainLattice
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_SplitWeil_secondCountable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.UnfoldShape
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.IndefiniteRowSideFullHecke.ExponentTerms
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
set_option linter.unusedSectionVars false
variable [MeasurableSpace k] [BorelSpace k]
namespace GlobalTheory.RootEx.UnfoldShape
theorem _root_.solution {ϖ : 𝒪[k]} (hϖ : Irreducible ϖ) {ψ : AddChar k Circle} (hψ : HasConductor ψ 1)
    {ν : Measure k} (hν : IsUnitVol ν) {L' : Submodule 𝒪[k] (n' → k)}
    {L : Submodule 𝒪[k] (n → k)} (hL : Submodule.IsLattice k L) (hle : L ≤ stdLat k n)
    {Ψ : Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k → ℂ}
    (hS : SuppIn Ψ (chainLat ϖ (c + 1) L') (chainLat ϖ c L))
    (hP : PeriodicMod ϖ Ψ (chainLat ϖ (c + 1) L') (chainLat ϖ c L))
    (T : Fin c → Finset (n ⊕ Fin c → k))
    (hT : ∀ i, IsReps ϖ (chainLat ϖ c L ⊓ Yle k n c (i.val + 1)) (T i))
    (x₀ : Matrix n n' k) (hx : MapsInto x₀ L' L) :
    opE ψ ν 1 Ψ x₀ = (resCard k : ℂ) ^ expo c (Fintype.card n) /
        (L.toAddSubgroup.relIndex (stdLat k n).toAddSubgroup : ℂ) ^ c *
      ∑ w ∈ Fintype.piFinset T, term ϖ ψ Ψ x₀ w := by
  have := hν.1
  have := secondCountable k
  have := volFree_invariant (n := n) (n' := n') (c := c) ν
  have h0 := coe_ne_zero hϖ
  obtain ⟨hfin, hvol⟩ := vol_perLat (n' := n') (c := c) hϖ hν hL hle
  have hcol : ∀ w ∈ Fintype.piFinset T, col (uncol n' fun i => ((ϖ : k) ^ (i.val + 2))⁻¹ • w i) =
      fun i => ((ϖ : k) ^ (i.val + 2))⁻¹ • w i := fun w hw =>
    col_uncol fun i => smul_mem_Yle _ ((hT i).1 _ (Fintype.mem_piFinset.1 hw i)).2
  have hsc : ∀ (i : Fin c) (v : n ⊕ Fin c → k),
      (ϖ : k) ^ (i.val + 1) • ((ϖ : k) ^ (i.val + 2))⁻¹ • v = (ϖ : k)⁻¹ • v := by
    intro i v
    rw [smul_smul]
    congr 1
    field_simp
    ring
  rw [opE_one_eq_volFree, GlobalTheory.RootEx.UnfoldShape.integral_periodic_eq_measure_mul_sum_cosets _ (volFree ν n n' c) (perLat ϖ n' c L) (measurableSet_perLat h0 hL) hfin _ _
    (Fintype.piFinset T) (fun w => uncol n' fun i => ((ϖ : k) ^ (i.val + 2))⁻¹ • w i), hvol]
  · congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hcol w hw, term, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, Finset.sum_div]
    congr 4
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · intro e h hh
    have h1 : colMat n' (col h) = (ϖ : k) • colMat n' ((ϖ : k)⁻¹ • col h) := by
      rw [← colMat_smul, smul_inv_smul₀ h0]
    have h2 : MapsInto (colMat n' ((ϖ : k)⁻¹ • col h)) (chainLat ϖ (c + 1) L') (chainLat ϖ c L) := by
      refine mapsInto_colMat fun i => ?_
      rw [Pi.smul_apply, smul_smul, pow_succ, mul_inv_cancel_right₀ h0]
      exact hh i
    have h3 : ψ (-∑ i, col h i (Sum.inr i)) = 1 := by
      refine psi_int hψ (neg_mem (sum_mem fun i _ => ?_))
      obtain ⟨a, ha⟩ := (mem_chainLat.1 (hh i)).2 i
      rw [Pi.smul_apply, smul_eq_mul, mul_comm] at ha
      rw [mul_right_cancel₀ (pow_ne_zero _ h0) ha]
      exact a.2
    simp only [col_add, pt_add, Pi.add_apply, Finset.sum_add_distrib, neg_add, AddChar.map_add_eq_mul, h3,
      mul_one]
    rw [h1, hP _ _ h2]
  · intro e he
    have hm := hS _ (left_ne_zero_of_mul he)
    have h1 : ∀ i : Fin c, (ϖ : k) ^ (i.val + 2) • col e i ∈ chainLat ϖ c L ⊓ Yle k n c (i.val + 1) := by
      intro i
      refine ⟨?_, smul_mem_Yle _ (col_mem_Yle e i)⟩
      have ha := scaled_basis_mem_chainLattice ϖ L' i.succ
      have := sub_mem (hm _ ha) (mapsInto_basePt hx _ ha)
      rw [pt_eq, Matrix.add_mulVec, add_sub_cancel_left] at this
      have e1 : colMat n' (col e) *ᵥ ((ϖ : k) ^ (i.succ.val + 1) • aux k n' i.succ) =
          (ϖ : k) ^ (i.val + 2) • col e i := by
        ext r
        rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, mulVec_auxiliaryBasisVectorSumFin_apply]
        simp [colMat]
      rwa [e1] at this
    choose w hw using fun i => ((hT i).2 _ (h1 i)).exists
    have hw' : w ∈ Fintype.piFinset T := Fintype.mem_piFinset.2 fun i => (hw i).1
    refine ⟨w, hw', fun i => ?_⟩
    have := ((mem_smul_iff_inv h0).1 (hw i).2).1
    rw [← hsc i, smul_sub ((ϖ : k) ^ (i.val + 2))⁻¹, inv_smul_smul₀ (pow_ne_zero _ h0)] at this
    rw [col_sub, hcol w hw']
    exact this
  · intro w hw w' hw' h
    funext i
    have hi := (hT i).1 _ (Fintype.mem_piFinset.1 hw i)
    have hi' := (hT i).1 _ (Fintype.mem_piFinset.1 hw' i)
    have h1 := h i
    rw [col_sub, hcol w hw, hcol w' hw', Pi.sub_apply, ← smul_sub, hsc] at h1
    refine ((hT i).2 _ hi).unique ⟨Fintype.mem_piFinset.1 hw i, by rw [sub_self]; exact zero_mem _⟩
      ⟨Fintype.mem_piFinset.1 hw' i, (mem_smul_iff_inv h0).2 ⟨h1, smul_mem_Yle _ (sub_mem hi.2 hi'.2)⟩⟩
end GlobalTheory.RootEx.UnfoldShape
