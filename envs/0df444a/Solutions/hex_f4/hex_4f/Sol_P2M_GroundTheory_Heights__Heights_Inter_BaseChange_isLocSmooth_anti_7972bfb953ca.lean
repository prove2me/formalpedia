-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isLocSmooth_anti_7972bfb953ca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:39:10.516283+00:00
-- url     : https://prove2.me/submissions/c39672cf-dcec-471c-b81a-d7bfb6d993d5

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Theorems.hex_28.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_zPts_anti_dec33c3416cc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomogIdeal IsMultiProjPrime)
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.BaseChange
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter.BaseChange
theorem _root_.solution {P Q : Ideal (MRing ι ℂ)} (h : P ≤ Q) {g : MCone ι → ℝ}
    (hg : IsLocSmooth P g) : IsLocSmooth Q g := by
  intro z hz
  obtain ⟨U, hU, G, hG, hgG⟩ := hg z (zPts_anti h hz)
  exact ⟨U, hU, G, hG, fun w hw => hgG w ⟨hw.1, zPts_anti h hw.2⟩⟩
end GroundTheory.Heights₂.Heights.Inter.BaseChange
