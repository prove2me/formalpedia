-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.ph_DsO_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:53:23.655722+00:00
-- url     : https://prove2.me/submissions/7692b95f-cb67-4c0e-8bb4-489e37d33ac3

import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
import Definitions.hex_ee.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_SymbolGeneratorData
import Theorems.hex_99.hex_7e.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_hr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_e8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_top_determinant
import Theorems.hex_a1.hex_c8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_window_holds_even_tops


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
theorem _root_.solution (s : ℤ) : MvPolynomial.map (algebraMap O (KK O)) (X.DsO s) =
    X.sb (Dtop p n' O X.Fr X.hH.2.2.1 X.g s) :=
  (subst_top_determinant X.S.w X.Fr X.hH.2.2.1 X.hg X.hH.2.2.2.2 s
    (window_holds_even_tops n' r X.Fr X.L₁ X.N₁ X.hV X.hH.2.2.2.2 (ph_hr X) s)).symm
end Formalism.MainNotions.G.symbolGeneratorData
