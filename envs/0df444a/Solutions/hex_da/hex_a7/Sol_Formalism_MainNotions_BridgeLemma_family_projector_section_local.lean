-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.family_projector_section_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:54:49.123136+00:00
-- url     : https://prove2.me/submissions/5422b156-bafd-43f0-aa0a-d87a2b99f705

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_4c.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyProjectorSectionLocal
import Theorems.hex_86.hex_9b.Thm_Formalism_MainNotions_BridgeLemma_projector_section_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Formalism.MainNotions.PlaceDegreeData.FamilyLocalProjectorOfAbstractProjector Fm :=
  fun h1 h2 h3 x i => projector_section_local (Fm.D x i) (h1 x i) (h2 x i) (h3 x i)
end Formalism.MainNotions.BridgeLemma
