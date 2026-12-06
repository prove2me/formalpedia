-- Prove2me | Theorems.hex_11.hex_fe.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_fd_prod__1028543b76b1
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_fd_prod__1028543b76b1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:54:46.523838+00:00
-- url     : https://prove2.me/theorems/11fef794-9bbb-5b95-b6d9-ddee22fe2ee1
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act C5 Coord K fd prod  1028543b76b1: P2 M Positivity Theory Siegel Weil Formula Act C5 Coord K fd prod  1028543b76b1
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act C5 Coord K fd prod  1028543b76b1 construction uses the P2 M Positivity Theory Siegel Weil Formula Act C5 Coord K fd prod  1028543b76b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalCoordinates/RationalCoordinateCountability/VaddInvBotProd.lean#L16-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalCoordinates/RationalCoordinateCountability/VaddInvBotProd.lean#L16-L51

import Definitions.hex_8a.hex_21.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousCA
import Definitions.hex_87.hex_d0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_VaddInvBotProd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal Pointwise
open MeasureTheory
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.CoordK

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_fd_prod__1028543b76b1 {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [MeasurableSpace X] [MeasurableSpace Y]
    {Γ : AddSubgroup X} {Δ : AddSubgroup Y}
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {s : Set X} {t : Set Y}
    (hs : IsAddFundamentalDomain Γ s μ) (ht : IsAddFundamentalDomain Δ t ν) :
    IsAddFundamentalDomain (Γ.prod Δ) (s ×ˢ t) (μ.prod ν) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«C5».«CoordK».«fd_prod'» := P2M_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_fd_prod__1028543b76b1
