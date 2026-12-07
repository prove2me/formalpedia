-- Prove2me | solution 2 for Formalism.REAL.f1alg_ct_comm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:46.995279+00:00
-- url     : https://prove2.me/submissions/f2a18d14-1d58-441f-97cf-1aedbf431a0c

import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.REAL
theorem solution {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (X * Y - Y * X)ᴴ = Yᴴ * Xᴴ - Xᴴ * Yᴴ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
