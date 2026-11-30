-- Prove2me | solution 1 for ChromaticReconstruction.sum_sigma_const_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T01:20:06.784417+00:00
-- url     : https://prove2.me/submissions/f99eede8-5289-430b-a5c5-eb99ee0f7d31

import Definitions.hex_c2.hex_c4.Def_RequestProject_LeafExtMaster
import Definitions.hex_ba.hex_e4.Def_RequestProject_CompStructure
import Definitions.hex_ba.hex_3a.Def_RequestProject_Uniform
import Theorems.hex_03.hex_c2.Thm_ChromaticReconstruction_killP1_X_one
import Theorems.hex_cb.hex_93.Thm_ChromaticReconstruction_leafExt_adj_inl_inl
import Theorems.hex_b5.hex_e0.Thm_ChromaticReconstruction_leafExt_adj_inl_inr
import Theorems.hex_67.hex_db.Thm_ChromaticReconstruction_leafExt_adj_inr_inl
import Theorems.hex_ed.hex_17.Thm_ChromaticReconstruction_leafExt_adj_inr_inr
attribute [local simp] ChromaticReconstruction.killP1_X_one
attribute [local simp] ChromaticReconstruction.leafExt_adj_inl_inl
attribute [local simp] ChromaticReconstruction.leafExt_adj_inl_inr
attribute [local simp] ChromaticReconstruction.leafExt_adj_inr_inl
attribute [local simp] ChromaticReconstruction.leafExt_adj_inr_inr



set_option autoImplicit true
open MvPolynomial Finset
open scoped Classical
noncomputable section
open ChromaticReconstruction
variable {V : Type*} [Fintype V]
namespace ChromaticReconstruction
theorem _root_.solution {M : Type*} [AddCommMonoid M] (n : ℕ) (h : V → M) :
    ∑ l : (Σ _ : V, Fin n), h l.1 = n • ∑ x, h x := by
  rw [Fintype.sum_sigma, smul_sum]
  simp
end ChromaticReconstruction
