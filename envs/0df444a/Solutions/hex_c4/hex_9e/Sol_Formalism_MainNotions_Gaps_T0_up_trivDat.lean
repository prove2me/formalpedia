-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.up_trivDat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:56:10.689524+00:00
-- url     : https://prove2.me/submissions/96e296e3-7dbf-4ff8-96a2-1922ead5174e

import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm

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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.T0
theorem _root_.solution (X : PJ D B P j) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ)
    (la : HeightOneSpectrum (𝓞 B.KO)) (ϖ : X.Ol la) (N : Submodule (X.Ol la) ↥(WL X ka la)) :
    (trivDat X S ka wL wF T la ϖ).up N = N := by
  rw [LocDat.up]
  have himg : ((trivDat X S ka wL wF T la ϖ).bc '' (N : Set ↥(WL X ka la))) = (N : Set ↥(WL X ka la)) :=
    Set.image_id _
  rw [himg]
  exact Submodule.span_eq N
end Formalism.MainNotions.Gaps.T0
