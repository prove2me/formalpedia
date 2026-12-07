-- Prove2me | solution 2 for GlobalTheory.PsCo.PcdConjLow.jm_diag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:23:43.708619+00:00
-- url     : https://prove2.me/submissions/2a744930-2b6d-4139-b773-cabe423f926f

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM)
open GlobalTheory.PsCo.Pc1 (rM Mode)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow
open Matrix
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution (ε : Fin n → Bool) :
    Formalism.REAL.Jm ε = Matrix.diagonal (fun a => if ε a then (1 : ℂ) else -1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
