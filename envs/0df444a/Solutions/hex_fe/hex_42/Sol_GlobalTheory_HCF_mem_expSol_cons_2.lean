-- Prove2me | solution 2 for GlobalTheory.HCF.mem_expSol_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:59:23.926712+00:00
-- url     : https://prove2.me/submissions/7eab06c7-e79a-44aa-ac89-2d6053134b6d

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.HCF
theorem solution {c : ℂ} {l : List ℂ} {f : ℝ → ℂ} :
    f ∈ expSol (c :: l) ↔ Differentiable ℝ f ∧ (deriv f - c • f) ∈ expSol l := by 
  exact Iff.rfl
