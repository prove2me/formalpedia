-- Prove2me | solution 1 for GlobalTheory.WeylDimGL.finrank_delSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:38:08.775893+00:00
-- url     : https://prove2.me/submissions/16214582-b9bb-4ee3-93d1-81cc640efd33

import Mathlib
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_28.hex_e5.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_FiniteDimensionalNablaSq
import Theorems.hex_9d.hex_72.Thm_GlobalTheory_WeylDimGL_finrank_nablaSq
import Theorems.hex_6d.hex_88.Thm_Formalism_L2_Col_nablaSq_eq_delSq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.WeylDimGL
namespace GlobalTheory.WeylDimGL
theorem _root_.solution (K : Type) [Field K] [CharZero K] (n : ℕ) (lam : DomWeight n) :
    (Module.finrank K (delSq K n lam) : ℚ) = Formalism.CountingSumsFrames.weylDim n lam.w := by
  rw [← Formalism.L2.Col.nablaSq_eq_delSq K lam]
  exact finrank_nablaSq K n lam
end GlobalTheory.WeylDimGL
