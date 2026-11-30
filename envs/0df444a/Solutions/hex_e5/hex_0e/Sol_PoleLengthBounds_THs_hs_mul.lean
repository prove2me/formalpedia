-- Prove2me | solution 1 for PoleLengthBounds.THs.hs_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:35:24.100499+00:00
-- url     : https://prove2.me/submissions/ef6e7be7-ac75-40f6-82c4-a3feacd9bffb

import Definitions.hex_0f.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_YmDerivSt
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_09.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_YmDeriv
import Definitions.hex_d4.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorHasse
import Theorems.hex_19.hex_d5.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
open PoleLengthBounds.THs
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
  (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
namespace PoleLengthBounds.THs
theorem _root_.solution (β : Idx D j G.N →₀ ℕ) (a b : Lw X la G.w) :
    hs G la β (a * b) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal β, hs G la q.1 a * hs G la q.2 b :=
  hasse_mul X la G.w β a b
end PoleLengthBounds.THs
