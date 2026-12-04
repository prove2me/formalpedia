-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.CR.sig_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:43:11.464638+00:00
-- url     : https://prove2.me/submissions/6c08d9f5-e49a-4744-9262-7691b64a10e8

import Definitions.hex_7b.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LocSec
import Definitions.hex_42.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_IILeft
import Definitions.hex_82.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ConjImaginaryPartFixed
import Theorems.hex_a8.hex_90.Thm_PositivityTheory_Rg_Sw_HSt_CR_sig_eq
import Theorems.hex_ef.hex_d0.Thm_PositivityTheory_Rg_Sw_HSt_CR_JJ_mul_JJ
import Theorems.hex_d0.hex_e6.Thm_PositivityTheory_Rg_Sw_LVs_II_JJ_conjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CR
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}
theorem solution (c : ℂ) (X : M2 n) : sig (c • X) = (starRingEnd ℂ c) • sig X := by
  simp only [PositivityTheory.Rg.Sw.HSt.CR.sig_eq, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
    Complex.star_def]

