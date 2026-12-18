-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Model.isProjOver_of_compactB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T04:37:21.404418+00:00
-- url     : https://prove2.me/submissions/5ae70361-02e3-4bbd-b335-b597eb624331

import Mathlib
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CompactBIffCompact
import Definitions.hex_02.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelIsProperOfCompactStatement
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProjOverOfIsQProjOverOfIsProper
import Definitions.hex_06.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProjOverOfCompactB
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bb.hex_cd.Thm_GlobalTheory_T_harrisTaylor_integralModel_isProper_of_compact
import Theorems.hex_b3.hex_18.Thm_GlobalTheory_UPel_isProjOver_of_isQProjOver_of_isProper
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
namespace GlobalTheory.UPel.HT
namespace Model
theorem _root_.solution (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R]
    [IsDomain R] [CharZero R] [IsNoetherianRing R] (b : Base D R) (N : ℕ) (_hN : 3 ≤ N) (_hNp : N.Coprime p)
    (hD : D.CompactB) (M : Model b N) : IsProjOver M.s :=
  GlobalTheory.UPel.isProjOver_of_isQProjOver_of_isProper R M.X M.s M.qproj
    (GlobalTheory.T.harrisTaylor_integralModel_isProper_of_compact p D R b N M hD)
end Model
end GlobalTheory.UPel.HT
