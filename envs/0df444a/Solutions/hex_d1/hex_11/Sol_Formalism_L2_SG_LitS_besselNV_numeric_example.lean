-- Prove2me | solution 1 for Formalism.L2.SG.LitS.besselNV_numeric_example
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:47:51.007613+00:00
-- url     : https://prove2.me/submissions/e66e4e4e-76c8-45f1-83a4-a3d91f073bc8

import Mathlib
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_17.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DegreeL2RangeHypothesis
import Definitions.hex_7f.hex_f6.Def_Formalism_PeriodIntegrals_KFinSmooth
import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_45.hex_8b.Def_Formalism_PeriodIntegrals_PhMeasCore
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_24.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassLand
import Definitions.hex_b2.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicBase
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Theorems.hex_10.hex_d2.Thm_Formalism_L2_SG_LitS_interlaceSetting_example

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LitS
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature MeasureTheory
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.L2.SG.LitS
theorem _root_.solution :
    2 ≤ 2 ∧ Even 2 ∧ Formalism.QuantumDeterminants.inWb 2 0 (Formalism.QuantumDeterminants.bvec (2 : Fin 3)) ∧ 0 < Formalism.QuantumDeterminants.Tz 2 0 (Formalism.QuantumDeterminants.bvec (2 : Fin 3)) ∧
      (∀ a : Fin 0, (fun i : Fin 0 => i.elim0 : Fin 0 → ℂ) a ≠ 0) ∧ Formalism.QuantumDeterminants.IsHCParam ![(3 : ℝ) / 2, -1 / 2] ∧
      Formalism.QuantumDeterminants.IsHCParam (lam48 2 0 ![1] ![1, 100000000000]) ∧
      InterlacingCondition 2 0 ![3 / 2, -1 / 2] ![1] ![1, 100000000000] ∧
      HalfIntegralDifference 2 0 ![3 / 2, -1 / 2] ![1] ![1, 100000000000] := by
  obtain ⟨-, hE, hz, hT, hc, hu, hl, hI, hH, -⟩ := interlaceSetting_example
  exact ⟨le_refl 2, hE, hz, hT, hc, hu, hl, hI, hH⟩
end Formalism.L2.SG.LitS
