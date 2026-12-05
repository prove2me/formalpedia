-- Prove2me | solution 1 for GlobalTheory.PsCo.PcdConjLow.mem_K_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:32:20.901538+00:00
-- url     : https://prove2.me/submissions/715d6081-ddb7-46c4-9a1e-49228546dc21

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
import Theorems.hex_33.hex_fa.Thm_Formalism_REAL_mem_KG
import Theorems.hex_30.hex_b6.Thm_GlobalTheory_PsCo_PcdConjLow_diag_mem_Kset
import Theorems.hex_13.hex_df.Thm_GlobalTheory_PsCo_PcdConjLow_inUJ_toM
import Theorems.hex_6a.hex_87.Thm_GlobalTheory_PsCo_PcdConjLow_mat_core
import Theorems.hex_ee.hex_01.Thm_GlobalTheory_PsCo_PcdConjLow_toM_mul_inv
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
theorem solution (s y : UJ ε) (d : Fin n → ℂ) (hs : toM s = Matrix.diagonal d)
    (hd : Function.Injective d) (h : y⁻¹ * s * y ∈ KG ε) : y ∈ KG ε := by
  rw [Formalism.REAL.mem_KG] at h ⊢
  have e : toM (y⁻¹ * s * y) = toM y⁻¹ * Matrix.diagonal d * toM y := by rw [← hs]; rfl
  rw [e] at h
  exact mat_core (toM y) (toM y⁻¹) d hd (toM_mul_inv y) (inUJ_toM y)
    (diag_mem_Kset d (by rw [← hs]; exact inUJ_toM s)) h
