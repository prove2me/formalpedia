-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdMeet.gcFundC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:22:54.558147+00:00
-- url     : https://prove2.me/submissions/a78cd2e3-4f58-4307-9a91-9368faec6ce5

import Definitions.hex_99.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolEqPf
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_c7.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolGcPf
import Theorems.hex_9f.hex_8a.Thm_Formalism_L2_SG_Pf_IdMeet_gcConjC_holds
import Theorems.hex_e2.hex_ce.Thm_Formalism_L2_SG_Pf_IdMeet_isSFund_conj
import Theorems.hex_10.hex_1e.Thm_Formalism_L2_SG_Pf_IdMeet_nocol_fund_exists
import Theorems.hex_e8.hex_c1.Thm_Formalism_L2_SG_Pf_IdMeet_nocolEqC_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdMeet
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical ENNReal
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.PoincareInHH.Cut
open Matrix
namespace Formalism.L2.SG.Pf.IdMeet
theorem _root_.solution : GcFundC := by
  intro D X Y u h
  obtain ⟨ρ, ⟨γ, κ, rfl⟩, -⟩ := Y.colReps u h
  obtain ⟨Ω, hΩ⟩ := nocol_fund_exists Y u ρ
  rw [nocolEqC_holds D X Y u ρ] at hΩ
  rw [gcConjC_holds D X u Y.hK γ ((Y.cs u).h ρ) κ]
  exact ⟨_, isSFund_conj X _ Ω hΩ _⟩
end Formalism.L2.SG.Pf.IdMeet
