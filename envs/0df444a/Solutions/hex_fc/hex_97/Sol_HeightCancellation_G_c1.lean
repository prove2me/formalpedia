-- Prove2me | solution 1 for HeightCancellation.G.c1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:18:11.021834+00:00
-- url     : https://prove2.me/submissions/831810d4-7d88-4fe2-9214-8c5b5984959d

import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
import Definitions.hex_15.hex_38.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_DetInvNe
import Theorems.hex_45.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_det_eq_blocks
import Theorems.hex_d5.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_eq_fromBlocks
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_0e.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_PB_omBundle_dualFrame
import Theorems.hex_1c.hex_a8.Thm_HeightCancellation_G_bdA
import Theorems.hex_30.hex_a1.Thm_HeightCancellation_G_bd_blk
import Theorems.hex_56.hex_ae.Thm_HeightCancellation_G_blk_apply
import Theorems.hex_fd.hex_73.Thm_HeightCancellation_G_bmul
import Theorems.hex_27.hex_6f.Thm_HeightCancellation_G_det_col
import Theorems.hex_ba.hex_9d.Thm_HeightCancellation_G_det_inv_ne
import Theorems.hex_b9.hex_05.Thm_HeightCancellation_G_det_rev
import Theorems.hex_ac.hex_a0.Thm_HeightCancellation_G_exists_adapt
import Theorems.hex_c2.hex_d0.Thm_HeightCancellation_G_flagO
import Theorems.hex_3f.hex_f2.Thm_HeightCancellation_G_flagW
import Theorems.hex_ed.hex_5e.Thm_HeightCancellation_G_frame_up
import Theorems.hex_07.hex_bc.Thm_HeightCancellation_G_om_blk
import Theorems.hex_95.hex_6e.Thm_HeightCancellation_G_rev_mul
import Theorems.hex_0a.hex_ec.Thm_HeightCancellation_G_tinv_mul
import Theorems.hex_c4.hex_cd.Thm_HeightCancellation_G_tinv_rev
import Theorems.hex_be.hex_90.Thm_HeightCancellation_G_tinv_tinv
import Theorems.hex_89.hex_c1.Thm_HeightCancellation_G_tri_blk
import Theorems.hex_13.hex_59.Thm_HeightCancellation_G_tri_rev
import Theorems.hex_56.hex_9b.Thm_HeightCancellation_G_val_inv
import Theorems.hex_8b.hex_da.Thm_HeightCancellation_G_w_blk
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HeightCancellation HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
theorem solution : C1 := by
  intro E _ _ _ H D l Xo c Y S K _ ι _ Φ _ y M 𝔐 tie 𝔐' Fl pr j z F τ ht hF hW hO
  obtain ⟨⟨v, hv⟩, hv'⟩ := omBundle_dualFrame 𝔐 τ _ hO
  obtain ⟨U, h, tU, dU, dh, vU⟩ := exists_adapt 𝔐'.tie.gen (𝔐'.all _) (frame_up ht (.inl τ) hW) (Fl.sub (.inl τ))
    (flagW ht hF τ)
  obtain ⟨U', h', tU', dU', dh', vU'⟩ := exists_adapt 𝔐'.tie.gen (𝔐'.all _) (frame_up ht (.inr τ) (hv' v hv))
    (Fl.sub (.inr τ)) (flagO ht hF τ hv)
  obtain ⟨bA, dA⟩ := bdA hF τ
  set A := ((F.T τ).map (algebraMap M.Ω Φ))⁻¹ * M.g τ with hA
  have dA' : (omBlock A).det ≠ 0 := fun h0 => dA (by rw [bA.det_eq_blocks, h0, zero_mul])
  have d1 : (h'.submatrix id Fin.rev).det ≠ 0 := det_col dh'
  refine ⟨blk (U'ᵀ⁻¹.submatrix Fin.rev Fin.rev) U, blk (h'.submatrix id Fin.rev)ᵀ⁻¹ h, bd_blk _ _,
    tri_blk (tri_rev tU' dU') tU, ?_, bd_blk _ _, ?_, fun a b => ?_⟩
  · rw [(bd_blk _ _).det_eq_blocks, om_blk, w_blk, det_rev]
    exact mul_ne_zero (det_inv_ne dU') dU
  · rw [(bd_blk _ _).det_eq_blocks, om_blk, w_blk]
    exact mul_ne_zero (det_inv_ne d1) dh
  · obtain ⟨a, rfl⟩ := (blockEquiv D.p D.q).surjective a
    obtain ⟨b, rfl⟩ := (blockEquiv D.p D.q).surjective b
    have e := congrFun (congrFun (bA.mul (bd_blk (U'ᵀ⁻¹.submatrix Fin.rev Fin.rev) U)).eq_fromBlocks a) b
    rw [Matrix.submatrix_apply, (bmul bA (bd_blk _ _)).1, (bmul bA (bd_blk _ _)).2, om_blk, w_blk] at e
    rw [blk_apply]
    show ValAt _ _ ((A * blk (U'ᵀ⁻¹.submatrix Fin.rev Fin.rev) U) (blockEquiv D.p D.q a) (blockEquiv D.p D.q b)) _
    rw [e]
    have z0 : ValAt 𝔐'.ξ z 0 0 := ⟨𝔐'.all _, 0, map_zero _, map_zero _⟩
    rcases a with a | a <;> rcases b with b | b
    · have e1 : omBlock A * U'ᵀ⁻¹.submatrix Fin.rev Fin.rev =
          (((omBlock A)ᵀ⁻¹.submatrix id Fin.rev * U').submatrix id Fin.rev)ᵀ⁻¹ := by
        have e2 : ((omBlock A)ᵀ⁻¹.submatrix id Fin.rev * U').submatrix id Fin.rev =
            (omBlock A)ᵀ⁻¹ * U'.submatrix Fin.rev Fin.rev := by
          have e3 : U' = (U'.submatrix Fin.rev id).submatrix Fin.rev id := by
            ext s t; simp
          conv_lhs => rw [e3, rev_mul]
          rfl
        rw [e2, tinv_mul, tinv_tinv dA', tinv_rev]
      rw [e1]
      exact (val_inv (A := (((omBlock A)ᵀ⁻¹.submatrix id Fin.rev * U').submatrix id Fin.rev)ᵀ)
        (h := (h'.submatrix id Fin.rev)ᵀ) (𝔐'.all _) (fun a b => vU' _ _) (by rwa [Matrix.det_transpose])).2 a b
    · exact z0
    · exact z0
    · exact vU a b
