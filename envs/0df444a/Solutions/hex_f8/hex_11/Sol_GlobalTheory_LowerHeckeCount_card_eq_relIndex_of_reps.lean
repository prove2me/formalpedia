-- Prove2me | solution 1 for GlobalTheory.LowerHeckeCount.card_eq_relIndex_of_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:41:40.139691+00:00
-- url     : https://prove2.me/submissions/13240738-0287-42f4-a480-f0a56da14e23

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockDetLowUEmb
import Definitions.hex_12.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardFilterLowerHeckeRepsEqRelIndexPow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke GlobalTheory.LowerHecke
open Classical
noncomputable section
open GlobalTheory GlobalTheory.LowerHeckeCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {D : Type} [Fintype D] [DecidableEq D]
namespace GlobalTheory.LowerHeckeCount
theorem _root_.solution {G : Type} [AddCommGroup G] (H K : AddSubgroup G) (F : Finset G)
    (hF : ∀ x ∈ F, x ∈ K) (hu : ∀ x ∈ K, ∃! y, y ∈ F ∧ x - y ∈ H) : F.card = H.relIndex K := by
  let f : F → K ⧸ H.addSubgroupOf K := fun y => QuotientAddGroup.mk ⟨y.1, hF y.1 y.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨y, hy⟩ ⟨y', hy'⟩ h
      have h' := QuotientAddGroup.eq.1 h
      rw [AddSubgroup.mem_addSubgroupOf] at h'
      have hyy : y' - y ∈ H := by
        have e : y' - y = -y + y' := by abel
        rw [e]; simpa using h'
      obtain ⟨z, -, hz⟩ := hu y' (hF y' hy')
      have e1 := hz y ⟨hy, hyy⟩
      have e2 := hz y' ⟨hy', by simp⟩
      exact Subtype.ext (e1.trans e2.symm)
    · intro q
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        obtain ⟨y, ⟨hy, hxy⟩, -⟩ := hu x.1 x.2
        refine ⟨⟨y, hy⟩, ?_⟩
        apply QuotientAddGroup.eq.2
        rw [AddSubgroup.mem_addSubgroupOf]
        have e : -y + x.1 = x.1 - y := by abel
        simpa [e] using hxy
  rw [AddSubgroup.relIndex, AddSubgroup.index, ← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card,
    Fintype.card_coe]
end GlobalTheory.LowerHeckeCount
