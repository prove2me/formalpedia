-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.JacquetKernel.finite_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T12:27:46.849486+00:00
-- url     : https://prove2.me/submissions/16b68f94-3224-46e5-8dfe-cea8e9fadf66

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_94.hex_4d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacquetKernel
import Theorems.hex_19.hex_0c.Thm_UpperTheory_TNZ_Grp_JacquetKernel_isCompact_NO
import Theorems.hex_bc.hex_a3.Thm_UpperTheory_TNZ_Grp_JacquetKernel_isOpen_zN
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.JacquetKernel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
namespace UpperTheory.TNZ.Grp.JacquetKernel
theorem _root_.solution (ϖ : kˣ) (m : ℕ) : Finite (↥G.NO ⧸ G.zN ϖ m) := by
  have : CompactSpace ↥G.NO := isCompact_iff_compactSpace.1 (isCompact_NO G)
  exact (G.zN ϖ m).quotient_finite_of_isOpen (isOpen_zN G ϖ m)
end UpperTheory.TNZ.Grp.JacquetKernel
