-- Prove2me | solution 3 for GroundTheory.PAdicHodge.SenTateChar.galOver_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:49:00.942332+00:00
-- url     : https://prove2.me/submissions/e4299ae0-14eb-4ead-a6ce-33f5a5667503

import Mathlib
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel Polynomial Module
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K]
omit [FiniteDimensional ℚ_[p] K]
theorem solution (M : IntermediateField K (PadicAlgCl p)) (σ : Gal(PadicAlgCl p/K))
    (hσ : σ ∈ M.fixingSubgroup) (y : PadicAlgCl p) : galOver M σ hσ y = σ y := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold galOver; first | rfl | simp_all | ring | omega | grind | aesop)
