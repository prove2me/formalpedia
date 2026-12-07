-- Prove2me | solution 1 for GlobalTheory.RatLatIndex.rowLat_le_stdLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:35:35.093747+00:00
-- url     : https://prove2.me/submissions/8a823a14-0d17-48a5-b4d5-700c8d472c5f

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEqStatement
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
import Definitions.hex_fc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcCompHolomorphic
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLe
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnectedStatement
import Definitions.hex_9f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIndexPreservedByAction
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_RatLatIndex_rowBasis_apply
import Theorems.hex_3a.hex_0c.Thm_GlobalTheory_RatLatIndex_mem_stdLat_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
noncomputable section
open GlobalTheory GlobalTheory.RatLatIndex
open Module
variable {g : ℕ}
namespace GlobalTheory.RatLatIndex
theorem _root_.solution (B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (hB : IsUnit B.det)
    (hZ : ∀ i j, ∃ k : ℤ, B i j = k) : rowLat B hB ≤ stdLat g := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, mem_stdLat_iff, rowBasis_apply]
  exact hZ i
end GlobalTheory.RatLatIndex
