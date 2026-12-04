-- Prove2me | solution 1 for Formalism.L2.S.Pv.MSTypP.typCount_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:25:52.350311+00:00
-- url     : https://prove2.me/submissions/0ac1ea85-1eb8-45c8-ab3c-509a0a0ab2dc

import Mathlib
import Definitions.hex_2f.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMSLeaf
import Definitions.hex_ec.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MSOrdP
import Definitions.hex_83.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolVFinal
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieFD
import Definitions.hex_e5.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedFinal
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_bd.hex_80.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MSTypP
import Theorems.hex_00.hex_ae.Thm_Formalism_L2_S_Pv_MSTypP_gAt_iff
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_62.hex_89.Thm_Formalism_L2_SG_Pf_AlTieFD_card_over
import Theorems.hex_f4.hex_c4.Thm_Formalism_L2_SG_Pf_DstarIdxPf_card_over
import Theorems.hex_fe.hex_69.Thm_Formalism_L2_SG_TypedSets_mem_typSet
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.MSTypP
open Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.Carrier.EnergyConst Formalism.L2.SG.Pf.Carrier.EnergyMS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.Pv.MSTypP
theorem _root_.solution : TypCount := by
  intro D X i
  have hc := Formalism.L2.SG.Pf.DstarIdxPf.card_over X i
  rw [← hc, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr ?_
  refine
    { toFun := fun p => ⟨p.1.1, (gAt_iff X p.1 i).1 (Finset.mem_filter.1 p.2).2⟩
      invFun := fun v => ⟨⟨v.1, ?_⟩, ?_⟩
      left_inv := fun p => rfl
      right_inv := fun v => rfl }
  · have hg0 := (D.host.g_prime 0).ne_zero
    have hg1 := (D.host.g_prime 1).ne_zero
    refine (mem_typSet X.B.I.F _ _ hg0 hg1 v.1).2 ?_
    fin_cases i
    · exact Or.inl v.2
    · exact Or.inr v.2
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact (gAt_iff X _ i).2 v.2
end Formalism.L2.S.Pv.MSTypP
