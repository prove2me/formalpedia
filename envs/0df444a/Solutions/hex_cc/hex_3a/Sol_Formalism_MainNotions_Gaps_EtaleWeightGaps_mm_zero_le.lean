-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.mm_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:51:51.772608+00:00
-- url     : https://prove2.me/submissions/d9fea44f-c29a-4022-9e22-9c03065ab73e

import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Definitions.hex_55.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseOrdBd
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem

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
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} {G : GlobalFamilyData X (addL wF wL T) wL wF}
  {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la) (S : Scal B)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (e : ℕ) (ζ : PtsG G la) : Q.mm S T 0 ζ ≤ Q.mm S T e ζ + e * ep (unifO X la G.N) ζ := by
  unfold LocalPointData.mm
  have h : (ep (unifO X la G.N) ζ : ℝ) * ((T : ℝ) * Q.nu S ζ - ((0 : ℕ) : ℝ)) =
      (ep (unifO X la G.N) ζ : ℝ) * ((T : ℝ) * Q.nu S ζ - (e : ℝ)) + (((e * ep (unifO X la G.N) ζ : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [h, Int.ceil_add_intCast]
  omega
end Formalism.MainNotions.Gaps.EtaleWeightGaps
