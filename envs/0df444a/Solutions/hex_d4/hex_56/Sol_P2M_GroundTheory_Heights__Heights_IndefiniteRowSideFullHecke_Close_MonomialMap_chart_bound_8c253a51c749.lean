-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_chart_bound_8c253a51c749
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:40:49.939157+00:00
-- url     : https://prove2.me/submissions/3a60ae06-ab89-43e9-b0ab-28682592c9f8

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_dd.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsWeightedHomogeneousMonomialOf
import Theorems.hex_9a.hex_67.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_bound_c1675dc826b8
import Theorems.hex_37.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_live_of_ne_76717d206e78
import Theorems.hex_d9.hex_93.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_mkF_eq_of_mem_c6a1a6b1f6e0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap
theorem _root_.solution {P : ArithVariety n} {A : HermLine n} {s : IntegralSection P A.deg} (hs : s.SupNormLE A 0)
    {z : Cone n ℂ} (hz : z ∈ P.points ℂ) {c : (k : ι) → Fin (n k + 1)} (hc : ∀ k, z k (c k) ≠ 0) :
    ∃ (d : ι → ℕ) (e : MvPolynomial (Coord n) ℤ), P.mkF e = s.toFun * P.mkF (chartMonomial c d) ∧
      ‖evalCone z e‖ ≤ ‖evalCone z (chartMonomial c d)‖ * A.metric z := by
  obtain ⟨d, e, he⟩ := s.regular c (GroundTheory.Heights₂.Heights.SectionSmall.live_of_ne hz hc)
  have h := GroundTheory.Heights₂.Heights.SectionSmall.mkF_eq_of_mem s he.2
  exact ⟨d, e, h, bound hs h hz⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap
