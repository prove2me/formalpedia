-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.binaryRunTags_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:15:04.933545+00:00
-- url     : https://prove2.me/submissions/1d488e98-6648-4cfa-b1b4-6a97d260cfa1

import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Mathlib.Data.List.SplitBy
import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Theorems.hex_b3.hex_75.Thm_MarshallHall_GeneralGrushko_binaryRuns_isChain
import Theorems.hex_54.hex_9b.Thm_MarshallHall_GeneralGrushko_binaryRuns_boundary
import Theorems.hex_df.hex_fc.Thm_MarshallHall_GeneralGrushko_binaryRun_allSame
import Theorems.hex_a2.hex_c5.Thm_P2M_MarshallHall_GeneralGrushko_binaryRunTag__eq_2209c089c60e
import Theorems.hex_ba.hex_af.Thm_MarshallHall_GeneralGrushko_binaryRunTag_index
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (u : List (Sum G H)) :
    (binaryRunTags (G := G) (H := H) u).IsChain
      (fun a b => binarySumIndex (G := G) (H := H) a ≠
        binarySumIndex (G := G) (H := H) b) := by
  rw [binaryRunTags, List.isChain_map]
  apply (binaryRuns_boundary (G := G) (H := H) u).imp
  rintro v w ⟨hv_mem, hw_mem, hv, hw, hboundary⟩
  rw [binaryRunTag'_eq v hv, binaryRunTag'_eq w hw]
  rw [binaryRunTag_index hv (binaryRuns_isChain hv_mem),
    binaryRunTag_index hw (binaryRuns_isChain hw_mem)]
  have hlast : binarySumIndex (G := G) (H := H) (v.getLast hv) =
      binarySumIndex (G := G) (H := H) (v.head hv) :=
    binaryRun_allSame hv (binaryRuns_isChain hv_mem) _ (List.getLast_mem hv)
  simpa [hlast] using hboundary
end MarshallHall.GeneralGrushko
