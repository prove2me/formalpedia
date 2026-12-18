-- Prove2me | solution 1 for Formalism.L2.Top3.BridgeRestT.toRows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:15:16.647789+00:00
-- url     : https://prove2.me/submissions/ea23021d-72b5-42e4-9747-57b74014d14b

import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
import Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
import Definitions.hex_8a.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwAllF
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_97.hex_f7.Def_Formalism_SharpRestriction_PageFix
import Definitions.hex_4b.hex_3c.Def_Formalism_SharpRestriction_Divisibility_SmallFirstModulusBelowScale
import Definitions.hex_4f.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_LinkGConcreteNoKer
import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
import Definitions.hex_f8.hex_cf.Def_Formalism_SharpRestriction_SmoothDesignExistence_AdmissibleTopsMertens
import Definitions.hex_a3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Definitions.hex_11.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_STiesR
import Definitions.hex_4c.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_LemmaBSecondBranchOfLength
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Definitions.hex_ed.hex_6b.Def_Formalism_LocalToGlobal_HilbertRowConditions_AllJoinP
import Definitions.hex_cb.hex_8d.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleOfInclusion
import Definitions.hex_56.hex_0c.Def_Formalism_LocalToGlobal_GroupLattices_ServiceOfTiedSelection
import Definitions.hex_b0.hex_b7.Def_Formalism_LocalToGlobal_Divisibility_RowsOfTiedSubspacesEq
import Definitions.hex_e3.hex_b3.Def_Formalism_LocalToGlobal_Divisibility_NumericScaleExponentEqExtended
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
import Definitions.hex_57.hex_81.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MinkowskiQ
import Definitions.hex_fa.hex_c9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DGamMink
import Definitions.hex_85.hex_e9.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkTied
import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bd.hex_b9.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsASD_cut
import Theorems.hex_6a.hex_d8.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsLatIn_cut
import Theorems.hex_ca.hex_06.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsSD_cut
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_f8.hex_fd.Thm_Formalism_MainNotions_G_Joints_F6_c2
import Theorems.hex_1a.hex_99.Thm_Formalism_MainNotions_G_Joints_F6_c3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT
open Formalism Formalism.L2 Formalism.L2.Top3
open Formalism.L2.DIV
namespace Formalism.L2.Top3
namespace BridgeRestT
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} {Rt : Σ' x0 : ℝ, ∀ x, Fm.x1 < x → x0 ≤ x → ∀ i : Fm.Ix x, DivisionRowsColumns (Fm.L x i)}
    {Cabs CH : ℝ} (r : BridgeRestT Fm Rt Cabs CH)
    (a : ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.LocalQuadraticParts.adm2 (Fm.D x i) (Fm.L x i))
    (c2 : Formalism.MainNotions.LocalQuadraticParts.ComplementTwoFamily Fm) :
    BridgeRowsT Fm Rt Cabs CH where
  pkg := r.pkg
  adm2 := by
    obtain ⟨x0, a⟩ := a
    refine ⟨max x0 (Fm.x1 + 1), fun x hx i => a x (le_trans (le_max_left _ _) hx) ?_ i⟩
    have := le_trans (le_max_right _ _) hx
    linarith
  cut := r.cut
  c3 := r.c3
  hh := r.hh
  c2 := c2
  c5 := r.c5
  bu := r.bu
  rr := r.rr
  la := r.la
end BridgeRestT
end Formalism.L2.Top3
