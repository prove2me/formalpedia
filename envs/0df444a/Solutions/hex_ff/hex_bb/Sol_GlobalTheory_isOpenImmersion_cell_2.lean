-- Prove2me | solution 2 for GlobalTheory.isOpenImmersion_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:40:21.947489+00:00
-- url     : https://prove2.me/submissions/8cd45e8c-f4b8-46be-a6d7-292ee2d30a42

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_70.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLuDecompositionExists
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersionStatement
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Theorems.hex_c0.hex_c1.Thm_GlobalTheory_schemeDominant_cell
import Theorems.hex_34.hex_20.Thm_GlobalTheory_T_schubert_cell_point_immersion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1))
    (w : ι → Equiv.Perm (Fin N)) : IsOpenImmersion (cell a l w) := by
  have : IsImmersion (cell a l w ≫ plEmb a l) := by
    rw [cell, flagPt_plEmb]
    exact GlobalTheory.T.schubert_cell_point_immersion ι κ N a l w
  have : IsImmersion (cell a l w) := IsImmersion.of_comp _ (plEmb a l)
  have : QuasiCompact (cell a l w) := quasiCompact_of_noetherianSpace_source _
  have : IsIso (cell a l w).imageι := (isIso_imageι_iff _).2 (schemeDominant_cell a l w)
  have := isOpenImmersion_toImage (cell a l w)
  rw [← (cell a l w).toImage_imageι]
  infer_instance
end GlobalTheory
