-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SzHypOf.dstar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:27:45.683743+00:00
-- url     : https://prove2.me/submissions/8c7e7558-80df-4232-9719-c5add61b6afb

import Mathlib
import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound
import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_22.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypOf
import Theorems.hex_25.hex_f7.Thm_Formalism_L2_SG_Pf_SzHypOf_card_places
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8d.hex_a6.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_card_places
import Theorems.hex_23.hex_1f.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_size
import Theorems.hex_f7.hex_e3.Thm_Formalism_MainNotions_BesselShellMomentBounds_card_places
import Theorems.hex_af.hex_7d.Thm_Formalism_MainNotions_BridgeLemma_szaData_f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SzHypOf
variable (D : D7) (e : InfinitePlace D.host.E ≃ D.what₂.Tau)
variable {D e}
namespace Formalism.L2.SG.Pf.SzHypOf
theorem _root_.solution (de : ℕ → ℝ) (T : ℕ) (du : ℝ) (u : D.what₂.Word) :
    ((Formalism.L2.SG.SpectralTiesReal.gOf D e).size de T du).Dstar = (Formalism.MainNotions.BridgeLemma.szaData D u).Dstar := by
  have hf1 : ((Formalism.L2.SG.SpectralTiesReal.gOf D e).size de T du).f = D.R.f := card_places D e
  have hf2 : (Formalism.MainNotions.BridgeLemma.szaData D u).f = D.R.f := Formalism.MainNotions.BridgeLemma.szaData_f D u
  have hd : ∏ w, ((Formalism.L2.SG.SpectralTiesReal.gOf D e).size de T du).dsig w = ∏ τ, (Formalism.MainNotions.BridgeLemma.szaData D u).dsig τ := by
    rw [← Equiv.prod_comp e]; rfl
  unfold Sz.SizeData.Dstar Sz.SizeData.idxRow
  rw [hd, hf1, hf2]
  rfl
end Formalism.L2.SG.Pf.SzHypOf
