-- Prove2me | solution 1 for Formalism.MainNotions.J.RamifiedRankLines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:32:10.928603+00:00
-- url     : https://prove2.me/submissions/14836f41-c693-467f-9bdd-7a7b39841210

import Definitions.hex_cd.hex_4d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfPartStatementsWithDelta
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_0a.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IntegralityOfCommutation
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_5e.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveExplicitHolds
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_31.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesMin
import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Theorems.hex_cd.hex_c4.Thm_Formalism_BasicNotions_D7_ram_slopes
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (h : ∀ u, product_first_zeroth_parts.family_property_and D u) : LevelPrimeBasicClauses D := by
  intro u
  obtain ⟨h1, h2, h3⟩ := h u
  obtain ⟨e1, e2, -⟩ := D.ram_slopes u
  have hM : LocalQuadraticParts.MuH D u = { D.div.Nu u with L := DV.MramL D u } := rfl
  refine ⟨?_, ?_, ?_⟩
  · have h1' := congrArg (Rat.cast : ℚ → ℝ) h1
    push_cast at h1'
    rw [h1']
    ring
  · rw [hM, e1]
    exact h2
  · rw [hM, e2]
    exact h3
end Formalism.MainNotions.J
