-- Prove2me | solution 1 for PositivityTheory.JMult1.dualSubC_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:49:06.850015+00:00
-- url     : https://prove2.me/submissions/feee2821-28d6-4dd4-ba33-b7ab3f41e78a

import Mathlib
import Definitions.hex_08.hex_bc.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_GelfandKazhdanDualOfHyp
import Definitions.hex_45.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MultiplicityOneRigidity_GelfandKazhdanDualOfRigidity
import Theorems.hex_7c.hex_5e.Thm_GlobalTheory_Published_JacquetShalikaRigidity_strong_multiplicity_one
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_5c.hex_1e.Thm_GlobalTheory_T_cuspidal_satake_almost_all
import Theorems.hex_a2.hex_41.Thm_PositivityTheory_PRW_SatakeDual_hasSat_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC PositivityTheory.PRW.GKD
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.JMult1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.JMult1
theorem _root_.solution (hJ : GlobalTheory.Published.JacquetShalikaRigidity)
    (hB : GlobalTheory.Published.CuspFormsBoundedGL) (ha : 1 ≤ a) {π : CuspSub E a} (hπ : IsNormalised π) : (dualSubC π).Iso π := by
  refine Quotient.exact (hJ.strong_multiplicity_one ha (CG.mk (dualSubC π)) (CG.mk π) ?_)
  filter_upwards [GlobalTheory.T.cuspidal_satake_almost_all π] with w hw
  obtain ⟨B, hw⟩ := hw
  exact ⟨B, PositivityTheory.PRW.SatakeDual.hasSat_dual hB hπ (dualSubC π) (fun ψ => ⟨fun ⟨φ, hφ, e⟩ => ⟨φ, hφ, e ▸ rfl⟩,
    fun ⟨φ, hφ, e⟩ => ⟨φ, hφ, Subtype.ext e.symm⟩⟩) w B hw, hw⟩
end PositivityTheory.JMult1
