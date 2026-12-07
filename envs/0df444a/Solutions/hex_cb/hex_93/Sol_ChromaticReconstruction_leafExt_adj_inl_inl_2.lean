-- Prove2me | solution 2 for ChromaticReconstruction.leafExt_adj_inl_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:37.575864+00:00
-- url     : https://prove2.me/submissions/3ff78b6a-4a5f-4fc7-b41c-5812130330e8

import Definitions.hex_f6.hex_d3.Def_RequestProject_PhiFormula
import Definitions.hex_c2.hex_c4.Def_RequestProject_LeafExtMaster
set_option autoImplicit true
open MvPolynomial Finset
open scoped Classical
noncomputable section
open ChromaticReconstruction
variable {K : Type*} [Fintype K] (S : SimpleGraph K) (m : K → ℕ)
variable {S m}
omit [Fintype K]
theorem solution {i j : K} :
    (leafExt S m).Adj (.inl i) (.inl j) ↔ S.Adj i j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
