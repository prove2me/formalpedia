-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__szOK_of_LatAx_2885de2d6138
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:54:16.758257+00:00
-- url     : https://prove2.me/submissions/82aaed4f-ab65-4f63-95af-d7f144bfec0a

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
import Definitions.hex_49.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormBallVolumes
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_b4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarScaling
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_c6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationScalesHeisenbergMeasure
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_e7.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaBOfComponents
import Definitions.hex_61.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChangeOfVariablesXy
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4e.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PSDKOnOfPSDK
import Definitions.hex_cf.hex_bf.Def_Formalism_HermitianCurvature_StatementTC
import Definitions.hex_cd.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RecursionWithDensities
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Theorems.hex_b8.hex_0b.Thm_P2M_Formalism_MainNotions_BridgeLemma__ta_ne_of_full_12ac67a07ed0
import Theorems.hex_eb.hex_b5.Thm_P2M_Formalism_MainNotions_BridgeLemma__ta_dual_ne_8407e486f728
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
open NumberField Finset Filter Topology
open scoped nonZeroDivisors ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₅
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.InterlacingSignCuts
variable (D : D7)
variable {D}
namespace Formalism.MainNotions.BridgeLemma₅
theorem _root_.solution {C1 C2 N T T' : ℝ} {δ : D.host.E} {x : D.what₂.Tau → LocalDataRealPlace D} {L : LatticeDataWithDual D}
    (hδ : δ ≠ 0) (hL : LatAx D δ L) (hp : SzPos C1 C2 N T T' δ x) : SzOK D C1 C2 N T T' δ x L (taLv D δ L) where
  x_pos := hp.x_pos
  l_pos := hp.l_pos
  p_pos := hp.p_pos
  aaV_ne := by
    intro b s hbs h0
    obtain ⟨_, hF, _, _, hdual, _⟩ := hL.2 b s hbs
    obtain ⟨l, hl, hl0⟩ := ta_dual_ne D δ hδ (L.La b s) hF.1
    have := hdual hl
    rw [h0] at this
    exact hl0 ((FractionalIdeal.mem_zero_iff _).1 this)
  aaP_ne := by
    intro b s hbs
    obtain ⟨_, _, hF', _, _, hlift⟩ := hL.2 b s hbs
    exact ta_ne_of_full D _ hF' _ hlift
  lift_mem := by
    intro b s hbs l hl
    obtain ⟨_, _, _, _, _, hlift⟩ := hL.2 b s hbs
    exact hlift hl
  dual_mem := by
    intro i h1 h2 l hl
    obtain ⟨_, _, _, _, hdual, _⟩ := hL.2 i 1 ⟨h1, le_rfl, by omega⟩
    exact hdual hl
end Formalism.MainNotions.BridgeLemma₅
