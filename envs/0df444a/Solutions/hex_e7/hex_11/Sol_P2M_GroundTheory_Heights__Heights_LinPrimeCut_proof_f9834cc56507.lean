-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinPrimeCut_proof_f9834cc56507
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:44:44.780945+00:00
-- url     : https://prove2.me/submissions/4cc20f01-0123-4877-9f0b-683bf7e31565

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
import Theorems.hex_28.hex_96.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_main_48a474c490de

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace LinPrimeCut
theorem _root_.solution : LinPrimeCut.Statement :=
  fun _ _ _ _ _ α M hα hM c hc => LinearPrimeSection.main α M hα hM c hc
end LinPrimeCut
end GroundTheory.Heights₂.Heights
