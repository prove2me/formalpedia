-- Prove2me | solution 3 for ChromaticReconstruction.leafExt_adj_inl_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:36.974957+00:00
-- url     : https://prove2.me/submissions/d09b1b09-58d5-4fe4-9892-947cc3721aad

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold leafExt; try unfold Adj; try unfold inl; first | tauto | simp_all | grind | aesop)
