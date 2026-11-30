-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.homOf_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:24:25.607258+00:00
-- url     : https://prove2.me/submissions/cb613c38-7c39-4f9c-b8ec-b4c5bac86143

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_4c.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyProjectorSectionLocal
import Theorems.hex_04.hex_09.Thm_Formalism_MainNotions_BridgeLemma_continuous_umat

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
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (h : IsURepOn (UJset ε) σ) (x : H) :
    Continuous fun g => homOf σ h g x :=
  (h.2.2 x).comp_continuous continuous_umat umat_mem
end Formalism.MainNotions.BridgeLemma
