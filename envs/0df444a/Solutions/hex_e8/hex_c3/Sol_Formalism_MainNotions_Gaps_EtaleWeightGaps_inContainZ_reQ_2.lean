-- Prove2me | solution 2 for Formalism.MainNotions.Gaps.EtaleWeightGaps.inContainZ_reQ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:05:43.90093+00:00
-- url     : https://prove2.me/submissions/b32231e7-aa10-4331-941a-a9043d563853

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_98.hex_c1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyQuotientBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} (G0 : GlobalFamilyData X ka wL wF) (rq : ℕ) (th : Fin rq → B.Mlat j ka)
theorem solution (la : HeightOneSpectrum (𝓞 B.KO)) (S : Scal B) (T : ℕ) :
    InContainZ ({ G0 with rq := rq, th := th } : GlobalFamilyData X ka wL wF) la S T ↔ InContainZ G0 la S T := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
