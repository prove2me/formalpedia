-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.ph_DsO_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:41:04.969804+00:00
-- url     : https://prove2.me/submissions/13d5d595-4f96-488d-be22-2b0efa08bbb7

import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
import Definitions.hex_ee.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_SymbolGeneratorData
import Theorems.hex_77.hex_46.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_T_mem
import Theorems.hex_d4.hex_06.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_det_mem_subalgebra_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "AA" => MvPolynomial (TV n' (r + K)) O
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (s : ℤ) : X.DsO s ∈ X.SS := det_mem_subalgebra_alt _ _ (ph_T_mem X s)
end Formalism.MainNotions.G.symbolGeneratorData
