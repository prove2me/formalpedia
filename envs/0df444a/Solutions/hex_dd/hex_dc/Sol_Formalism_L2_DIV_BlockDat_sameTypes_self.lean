-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.sameTypes_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:02:27.701131+00:00
-- url     : https://prove2.me/submissions/100cdc3a-75ee-4d9d-ad19-934753a1e0e8

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_e5.hex_16.Thm_Formalism_L2_DIV_sum_eigProj
import Theorems.hex_6c.hex_ea.Thm_Formalism_L2_DIV_BlockDat_mem_goodPart_iff
import Theorems.hex_cd.hex_d0.Thm_Formalism_L2_DIV_BlockDat_mem_ixFin
import Theorems.hex_2d.hex_ae.Thm_Formalism_L2_DIV_BlockDat_gaOp_mul
import Theorems.hex_e1.hex_9b.Thm_Formalism_L2_DIV_BlockDat_gaOp_fix
import Theorems.hex_a6.hex_b0.Thm_Formalism_L2_DIV_BlockDat_exists_vE_of_fix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_37.hex_9c.Thm_Formalism_L2_Col_commute_eigProj
import Theorems.hex_9c.hex_56.Thm_Formalism_L2_Col_eigProj_apply_mem
import Theorems.hex_69.hex_45.Thm_Formalism_L2_DIV_good_at_spec
import Theorems.hex_7c.hex_b6.Thm_Formalism_L2_DIV_idemOf_mul_self
import Theorems.hex_d0.hex_ec.Thm_Formalism_L2_DIV_level_idempotent_bot
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms)
namespace Formalism.L2.DIV.BlockDat
theorem _root_.solution {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s)
    (hX : ∀ χ ∈ ℓ.X, IsAbsIrrChar χ) :
    B.invariantGoodPart ℓ ≤ B.inV0 ℓ (Col.eigSum B.op fun x => ∃ Sg ∈ B.ixFin ℓ.X, B.HasRes Sg x) := by
  classical
  intro u hu
  rw [mem_goodPart_iff]
  set φ := B.S.basis.equivFun.symm ((B.vE ℓ).mulVec u) with hφ
  have hφZ : φ ∈ B.ZH := (B.mem_goodPart_iff ℓ _ _).1 hu
  set a := goodAt ℓ.X ℓ.P ℓ.ψ with ha
  set a0 := goodAt ℓ.X (⊥ : Subgroup G) 1 with ha0
  have hidem : a * a = a := (good_at_spec K v0 hv0 G ℓ.X hX ℓ.P ℓ.ψ).idem
  have ha0a : a0 * a = a := by
    rw [ha0, ha, goodAt, goodAt, level_idempotent_bot K G 1, mul_one, ← mul_assoc, idemOf_mul_self ℓ.X hX]
  have hAφ : B.S.gaOp B.r a φ = φ := B.gaOp_fix ℓ hidem u
  have hA0φ : B.S.gaOp B.r a0 φ = φ := by
    conv_lhs => rw [← hAφ]
    rw [← gaOp_mul, ha0a, hAφ]
  have hcomm : ∀ k, Commute (B.op k) (B.S.gaOp B.r a0) := by
    intro k
    unfold CSD.gaOp
    exact Commute.sum_right _ _ _ fun t _ => (h.opG k t).smul_right _
  obtain ⟨F, hF⟩ := Col.exists_finset_occurs h.comm
  let HB : (B.Pl × ℕ → K) → Prop := Col.HasBlocks B.n B.q B.t B.bl
  let ι := {x // x ∈ F.filter HB}
  let C : ι → (B.Pl × ℕ → K) → Prop := fun i x => x = i.1
  have hex : ∀ i j : ι, i ≠ j → ∀ x, C i x → ¬ C j x :=
    fun i j hij x hx hx' => hij (Subtype.ext (hx.symm.trans hx'))
  have h1 : φ ∈ Col.eigSum B.op fun x => ∃ i, C i x := by
    have e : Col.eigSum B.op HB = Col.eigSum B.op fun x => ∃ i, C i x :=
      Col.eigSum_congr fun x hx => ⟨fun hb => ⟨⟨x, Finset.mem_filter.2 ⟨(hF x).1 hx, hb⟩⟩, rfl⟩,
        fun ⟨i, hi⟩ => hi ▸ (Finset.mem_filter.1 i.2).2⟩
    rw [← e]; exact hφZ
  rw [← sum_eigProj h.comm h.split C hex h1]
  refine Submodule.sum_mem _ fun i _ => ?_
  set ψ' := Col.eigProj h.comm h.split (C i) φ with hψ'
  by_cases h0 : ψ' = 0
  · rw [h0]; exact Submodule.zero_mem _
  have hmem : ψ' ∈ Col.eigAt B.op i.1 := by
    have h2 : Col.eigSum B.op (C i) ≤ Col.eigAt B.op i.1 := iSup₂_le fun x hx => by rw [hx]
    exact h2 (Col.eigProj_apply_mem h.comm h.split _ φ)
  have hψA : B.S.gaOp B.r a0 ψ' = ψ' := by
    have h2 := congrArg (fun f : Module.End K B.S.Forms => f φ)
      (Col.commute_eigProj h.comm h.split (C i) hcomm).eq
    simp only [Module.End.mul_apply] at h2
    rw [hψ', ← h2, hA0φ]
  have hb : HB i.1 := (Finset.mem_filter.1 i.2).2
  choose c hc using hb
  let Sg : Pl0 → K[X] := fun P0 => if hP : ∃ P, B.pl P = P0 then c hP.choose else 1
  have hSg : ∀ P, Sg (B.pl P) = c P := by
    intro P
    have hP : ∃ P', B.pl P' = B.pl P := ⟨P, rfl⟩
    simp only [Sg, dif_pos hP]
    rw [h.pl_inj hP.choose_spec]
  have hres : B.HasRes Sg i.1 := by
    intro P
    rw [hSg P, mul_comm]
    exact hc P
  refine Col.eigAt_le_eigSum (C := fun x => ∃ Sg ∈ B.ixFin ℓ.X, B.HasRes Sg x) ⟨Sg, ?_, hres⟩ hmem
  rw [B.mem_ixFin h.comm]
  refine ⟨fun P0 hP0 => ?_, ?_⟩
  · have hP : ¬ ∃ P, B.pl P = P0 := fun ⟨P, hP⟩ => hP0 ⟨P, hP⟩
    simp only [Sg, dif_neg hP]
  · obtain ⟨u0, hu0⟩ := B.exists_vE_of_fix (Lvl.full ℓ.X) hψA
    intro hbot
    have hu0mem : u0 ∈ B.inV0 (Lvl.full ℓ.X) (B.partF Sg) := by
      rw [mem_goodPart_iff, hu0]
      exact Col.eigAt_le_eigSum (C := B.HasRes Sg) hres hmem
    rw [hbot, Submodule.mem_bot] at hu0mem
    apply h0
    rw [← hu0, hu0mem, Matrix.mulVec_zero, map_zero]
end Formalism.L2.DIV.BlockDat
