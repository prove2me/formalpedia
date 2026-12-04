-- Prove2me | solution 1 for Formalism.L2.S.Pv.Mom.lowKOneAt_of_tieG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:18:17.81032+00:00
-- url     : https://prove2.me/submissions/b0eb3afa-3a5e-4940-b3eb-ec771efe7a26

import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
import Definitions.hex_b0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomTie
import Definitions.hex_a1.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbClosed
import Definitions.hex_df.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HCFiniteKMultiplicityGapped
import Definitions.hex_2a.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeGapDS
import Definitions.hex_5b.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurD
import Theorems.hex_75.hex_1b.Thm_Formalism_MainNotions_BridgeDS3_lowest_K_type_mult_one_gapped
import Theorems.hex_6b.hex_05.Thm_Formalism_MainNotions_GapDS_thrDS_le
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.CayleySignature Formalism.L2.SG.BesselSplit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOneG]
namespace Formalism.L2.S.Pv.Mom
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn : ℝ)
    (hT : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 → ParamTieG D Cn) :
    Formalism.MainNotions.S.Pv.Mom.LowKOneAt D large₂ C' Cl Cg cb Cu cT CT C0 Cn := by
  intro hH τ lam' hl hHC H _ _ σ hDS S S' h1 h2
  obtain ⟨-, hG⟩ := hT hH
  obtain ⟨h, hgap, hok⟩ := hG τ lam' hl hHC
  refine Formalism.MainNotions.BridgeDS3.lowest_K_type_mult_one_gapped _ _ _ H σ hHC hDS h hgap ?_ S S' h1 h2
  have ht := Formalism.MainNotions.GapDS.thrDS_le (epsSH D.R)
  obtain ⟨-, h120, -, -⟩ := hok
  have hn1 : (1 : ℝ) ≤ ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * D.R.rS + D.R.k + 1)
  have : ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3 + 1 < 120 * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ hn1
    linarith
  linarith
end Formalism.L2.S.Pv.Mom
