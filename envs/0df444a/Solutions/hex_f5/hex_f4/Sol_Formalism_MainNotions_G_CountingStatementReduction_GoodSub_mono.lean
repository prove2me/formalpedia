-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.GoodSub_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:25:26.626156+00:00
-- url     : https://prove2.me/submissions/2bb3739f-d4e5-4659-a3f9-8029ee3aab10

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_ac.hex_84.Thm_Formalism_MainNotions_G_CountingStatementReduction_vLE_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} {V : Type*}
  [AddCommGroup V] [Module O V] {be : V → V → KK O} {L L₁ : Submodule O V} {D D' κ : ℝ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (h : D ≤ D') (hg : GoodSub p be L L₁ D) : GoodSub p be L L₁ D' :=
  ⟨hg.1, fun u hu => by obtain ⟨u', hu', hv⟩ := hg.2 u hu; exact ⟨u', hu', vLE_mono h hv⟩⟩
end Formalism.MainNotions.G.CountingStatementReduction
