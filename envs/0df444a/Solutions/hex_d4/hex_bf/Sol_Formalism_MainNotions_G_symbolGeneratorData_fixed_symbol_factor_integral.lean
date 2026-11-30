-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.fixed_symbol_factor_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:27:08.008416+00:00
-- url     : https://prove2.me/submissions/436c04bc-1163-44c3-9286-08175918cef5

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Theorems.hex_0e.hex_a0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_Del
import Theorems.hex_8b.hex_6a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_Dtop
import Theorems.hex_7e.hex_d3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_mul
import Theorems.hex_2c.hex_c4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_pow
import Theorems.hex_15.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_prod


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
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (c' : ℕ) : bc_IT X.Fr (X.fixedSymbolFactor c') := by
  have hn := X.hH.2.2.2.2
  have hr : 1 ≤ r := by have := X.hH.2.1; omega
  unfold Ctx.fixedSymbolFactor Ctx.sb
  refine bc_IT_mul (bc_IT_mul (bc_IT_pow ?_ _) (bc_IT_prod _ _ fun j _ =>
    bc_IT_pow (bc_IT_Del X.S.w X.Fr X.hV hn X.hH.2.2.1 X.hg j) _)) ?_
  · unfold R0
    rw [map_prod]
    refine bc_IT_prod _ _ fun j _ => ?_
    rw [map_pow]
    exact bc_IT_pow (bc_IT_Del X.S.w X.Fr X.hV hn X.hH.2.2.1 X.hg j) _
  · unfold DtopProd
    rw [map_prod]
    refine bc_IT_prod _ _ fun s _ => ?_
    rw [map_pow]
    exact bc_IT_pow (bc_IT_Dtop X.S.w X.Fr X.hV hn hr X.hH.2.2.1 X.hg _) _
end Formalism.MainNotions.G.symbolGeneratorData
