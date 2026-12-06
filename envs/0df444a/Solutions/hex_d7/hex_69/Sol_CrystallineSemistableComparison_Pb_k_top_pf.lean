-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.k_top_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:29:25.540823+00:00
-- url     : https://prove2.me/submissions/acf7cfc7-9eb2-4ca5-bace-77a18b116cb6

import Mathlib
import Definitions.hex_44.hex_6a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreStH
import Definitions.hex_7b.hex_57.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_KIsoPf
import Definitions.hex_c7.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFiltrationVanishesAboveDimensionStatement
import Definitions.hex_09.hex_20.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_KTopPf
import Theorems.hex_2a.hex_f6.Thm_CrystallineSemistableComparison_Pb_globSerreSt_h
import Theorems.hex_a5.hex_a7.Thm_CrystallineSemistableComparison_Pb_globVanSt_h
import Theorems.hex_e5.hex_6b.Thm_CrystallineSemistableComparison_Pb_gr_aff_pf
import Theorems.hex_fc.hex_ce.Thm_CrystallineSemistableComparison_Pb_k_iso_pf
import Theorems.hex_3a.hex_80.Thm_CrystallineSemistableComparison_Pb_locGr_h
import Theorems.hex_ed.hex_a9.Thm_CrystallineSemistableComparison_Pb_locVan_h
import Theorems.hex_37.hex_2d.Thm_CrystallineSemistableComparison_Pb_polyTf_h
import Theorems.hex_9e.hex_7e.Thm_GlobalTheory_T_hodge_filtration_vanishes_above_dimension
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution : ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] (d : ℕ)
    [SmoothOfRelativeDimension d q] (j : ℕ), ∀ x ∈ FilR q j (d + 1), x = 0 :=
  GlobalTheory.T.hodge_filtration_vanishes_above_dimension locGr_h locVan_h polyTf_h globSerreSt_h globVanSt_h k_iso_pf gr_aff_pf
end CrystallineSemistableComparison.Pb
