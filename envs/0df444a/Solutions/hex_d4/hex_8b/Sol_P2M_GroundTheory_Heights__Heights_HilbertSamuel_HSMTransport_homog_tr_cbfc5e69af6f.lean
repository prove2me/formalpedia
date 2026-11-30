-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_homog_tr_cbfc5e69af6f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:59:04.132952+00:00
-- url     : https://prove2.me/submissions/0c38eb0f-19e4-46a9-a600-fbf935c3a345

import Mathlib
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ff.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHSMTransport
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Definitions.hex_d7.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHSMTransport
import Theorems.hex_2c.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_isMultiHomog_subZ_422a1b6c4af1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] [DecidableEq (Ix κ)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
theorem _root_.solution (d : HSMDatum D Ω κ) (M : Ix κ → Ix κ → ℤ) :
    IsMultiHomogIdeal (ι := GlobalTheory κ) (d.J.map (subZ M)) := by
  obtain ⟨S, hS, hJS⟩ := d.R.homog
  refine ⟨subZ M '' S, ?_, ?_⟩
  · rintro f ⟨g, hg, rfl⟩
    obtain ⟨a, ha⟩ := hS g hg
    exact ⟨a, isMultiHomog_subZ M ha⟩
  · rw [hJS, Ideal.map_span]
end GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
