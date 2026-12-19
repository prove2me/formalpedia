-- Prove2me | Theorems.hex_2d.hex_85.Thm_GlobalTheory_Mem_LiteralAutomorphy_GridRow_hasGrid_of_full
-- name    : GlobalTheory.Mem.LiteralAutomorphy.GridRow.hasGrid_of_full
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T23:58:51.169413+00:00
-- url     : https://prove2.me/theorems/2d85fb0b-5702-5c27-9a7d-ef767f4d7ec1
-- title:
--   Grid Row: has Grid of full
-- statement:
--   The Grid Row construction uses the has Grid of full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GridFieldHasLattices.lean#L56-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GridFieldHasLattices.lean#L56-L65

import Mathlib
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GKeyFin
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_7d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistsAtLinked
import Definitions.hex_53.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowRatW
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_77.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvPSizeRowsDlog
import Definitions.hex_e2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GridFieldHasLattices
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_b3.hex_6a.Thm_Formalism_G0_TopsChoiceProbabilityLemmas_partC
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.RowEx GlobalTheory.Mem.LiteralAutomorphy
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.ChiGrid
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiteralAutomorphy GlobalTheory.Mem.LiteralAutomorphy.GridRow
variable {D : Formalism.BasicNotions.D7} {L : Formalism.BasicNotions.SizeData₂ D} {hT : Formalism.BasicNotions.GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D}
  {Kc : Formalism.MainNotions.G.Consts} {Y : Formalism.BasicNotions.DivX D} {cX : Formalism.BasicNotions.ExtraC} {ex : Formalism.BasicNotions.Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}

theorem GlobalTheory.Mem.LiteralAutomorphy.GridRow.hasGrid_of_full (p : PtAt ex Csz) (CF : ℝ) (hp : p.Ties)
    (hs : TwistedPlaceChoiceLiesOverPair D ex.nch)
    (hc : ∀ w, TwistedAt D w → BlochKatoReduction.Gen.QOk D.ntw (ex.nch.twI w) (ex.nch.Q w))
    (hpw : ∃ N0 : D.ntw.Tw → ℕ, ∀ w, TwistedAt D w → ∀ a : ℤ, IsCoprime a (D.ntw.l (ex.nch.twI w) : ℤ) →
      BlochKatoReduction.Gen.partC N0 (ex.nch.twI w) (ex.nch.Q w) (ex.nch.k' w) (ex.nch.psi' w ^ a) (twEps D (ex.nch.twI w)))
    (G : Grid p CF) (h2 : FieldHas G (Formalism.L2.Host.embLL0 D)) (h4 : GlobalTheory.LamTie.IsLamTieFull D.ntw (lamOf G))
    (hF : Full p.R.toRealDat G) : HasGrid (@Fld) p CF := by sorry
