-- Prove2me | solution 1 for GlobalTheory.DegCnt.PosJ.ref_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:21:41.443649+00:00
-- url     : https://prove2.me/submissions/f1459d7e-6bc5-471b-8386-45884f79837d

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadingMinorsProdDenominatorUnitriangularFactors
import Definitions.hex_86.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesPairingStabilizerBlockDiagonal
import Definitions.hex_8b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagLatticesNearUnderStabiliser
import Theorems.hex_e4.hex_2b.Thm_GlobalTheory_DegCnt_PosJ_mem_Xa
import Theorems.hex_49.hex_ef.Thm_GlobalTheory_DegCnt_PosJ_e_ej
import Theorems.hex_14.hex_99.Thm_P2M_GlobalTheory_DegCnt_PosJ_e_ej__64ac8e250dcf
import Theorems.hex_ce.hex_40.Thm_GlobalTheory_DegCnt_PosJ_ist_ej
import Theorems.hex_ce.hex_d0.Thm_GlobalTheory_DegCnt_PosJ_exists_mono
import Theorems.hex_ef.hex_4b.Thm_GlobalTheory_DegCnt_PosJ_ref_coef
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.PosJ
open GlobalTheory.HL Matrix Formalism.MainNotions.S.Loc
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ} (N : NF H r)
namespace GlobalTheory.DegCnt.PosJ
theorem _root_.solution :
    (∀ a, ∀ t ∈ N.aa (Fin.castLE N.j_le a), t • ej N.F N.j_le a ∈ N.P0) ∧
    (∀ a, ∀ t ∈ N.aa (Fin.castLE N.j_le a), t • ej N.F' N.j_le a ∈ N.P0) ∧
    (∀ y ∈ N.P0, y ∈ N.F.Xa N.j → ∃ c : Fin N.j → K, (∀ a, c a ∈ N.aa (Fin.castLE N.j_le a)) ∧
      y = ∑ a, c a • ej N.F N.j_le a) ∧
    (∀ y ∈ N.P0, y ∈ N.F'.Xa N.j → ∃ c : Fin N.j → K, (∀ a, c a ∈ N.aa (Fin.castLE N.j_le a)) ∧
      y = ∑ a, c a • ej N.F' N.j_le a) := by
  obtain ⟨σ, β, c, hσ, -, -, -, hc, hW⟩ := exists_mono N
  have hσi : ∀ a b, σ a = σ b ↔ a = b := fun a b => ⟨fun h => by rw [← hσ a, h, hσ], fun h => by rw [h]⟩
  refine ⟨fun a t ht => ?_, fun a t ht => ?_, fun y hy hyX => ?_, fun y hy hyX => ?_⟩
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_iSup_of_mem (Fin.castLE N.j_le a) ⟨t, ht, rfl⟩)))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
      (Submodule.mem_iSup_of_mem (Fin.castLE N.j_le a) (Submodule.mem_iSup_of_mem a.2 ⟨t, ht, rfl⟩))))
  · obtain ⟨x, -, hx⟩ := (mem_Xa N.F N.j_le le_rfl y).1 hyX
    refine ⟨x, fun a => ?_, hx⟩
    have hd : ∀ b, H.B (ej N.F N.j_le b) ((star (c a))⁻¹ • ej N.F' N.j_le (σ a)) = if b = a then 1 else 0 := by
      intro b
      rcases eq_or_ne b a with h | h
      · simp [hW, h, hc, starRingEnd_apply]
      · simp [hW, h, hσi, h.symm]
    have := ref_coef N ((star (c a))⁻¹ • ej N.F' N.j_le (σ a)) (N.aa (Fin.castLE N.j_le a))
      (fun b t ht => by
        rw [hd]; split_ifs with h
        · rw [mul_one, ← h]; exact ht
        · simp)
      (fun b t _ => by
        have : H.B (ej N.F' N.j_le b) (ej N.F' N.j_le (σ a)) = 0 := e_ej _ _ _ _
        simp [this])
      (fun b hb => by simp [e_ej' N b hb]) (fun b hb => by simp [(ist_ej N b hb _).2]) y hy
    rw [hx] at this
    simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hd, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using this
  · obtain ⟨x, -, hx⟩ := (mem_Xa N.F' N.j_le le_rfl y).1 hyX
    refine ⟨x, fun a => ?_, hx⟩
    have hd : ∀ b, H.B (ej N.F' N.j_le b) ((c (σ a))⁻¹ • ej N.F N.j_le (σ a)) = if b = a then 1 else 0 := by
      intro b
      rw [← H.herm, map_smul, LinearMap.smul_apply, hW, hσ]
      split_ifs <;> simp [hc]
    have := ref_coef N ((c (σ a))⁻¹ • ej N.F N.j_le (σ a)) (N.aa (Fin.castLE N.j_le a))
      (fun b t _ => by
        have : H.B (ej N.F N.j_le b) (ej N.F N.j_le (σ a)) = 0 := e_ej _ _ _ _
        simp [this])
      (fun b t ht => by
        rw [hd]; split_ifs with h
        · rw [mul_one, ← h]; exact ht
        · simp)
      (fun b _ => by simp [e_ej]) (fun b hb => by simp [(ist_ej N b hb _).1]) y hy
    rw [hx] at this
    simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hd, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using this
end GlobalTheory.DegCnt.PosJ
