-- Prove2me | solution 1 for Formalism.L2.Col.rowFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:41:39.193489+00:00
-- url     : https://prove2.me/submissions/c1e02609-3f6c-463a-851f-367c50bd76b9

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_60.hex_5f.Def_Formalism_FormalDegreeBessel_FdegFactorial
import Definitions.hex_3b.hex_d3.Def_Formalism_LocalToGlobal_Columns_ReferenceActionRationalLevels
import Theorems.hex_1d.hex_19.Thm_Formalism_L2_Col_MtCSD_good
import Theorems.hex_82.hex_7c.Thm_Formalism_L2_Col_MtCSD_rat
import Theorems.hex_a7.hex_0d.Thm_Formalism_L2_Col_MtH_good
import Theorems.hex_86.hex_f5.Thm_Formalism_L2_Col_MtKCSD_good
import Theorems.hex_c2.hex_65.Thm_Formalism_L2_Col_MtKCSD_rat
import Theorems.hex_3b.hex_24.Thm_Formalism_L2_Col_MtildeCSD_good
import Theorems.hex_be.hex_97.Thm_Formalism_L2_Col_MtildeCSD_rat
import Theorems.hex_56.hex_9c.Thm_Formalism_L2_Col_MtildeH_good
import Theorems.hex_82.hex_ad.Thm_Formalism_L2_Col_MtildeKCSD_good
import Theorems.hex_51.hex_79.Thm_Formalism_L2_Col_MtildeKCSD_rat
import Theorems.hex_73.hex_41.Thm_Formalism_L2_Col_mtK_good
import Theorems.hex_3c.hex_08.Thm_Formalism_L2_Col_mtK_rat
import Theorems.hex_48.hex_02.Thm_Formalism_L2_Col_mt_good
import Theorems.hex_00.hex_ae.Thm_Formalism_L2_Col_mt_rat
import Theorems.hex_ad.hex_2b.Thm_Formalism_L2_Col_mtildeK_good
import Theorems.hex_a9.hex_9e.Thm_Formalism_L2_Col_mtildeK_rat
import Theorems.hex_b2.hex_6c.Thm_Formalism_L2_Col_mtilde_good
import Theorems.hex_07.hex_5f.Thm_Formalism_L2_Col_mtilde_rat
import Theorems.hex_45.hex_a8.Thm_Formalism_L2_Col_unipotentActionClassSum_good
import Theorems.hex_5e.hex_bf.Thm_Formalism_L2_Col_unipotentActionClassSum_rational
import Theorems.hex_74.hex_8f.Thm_Formalism_L2_Col_unipotentActionForms_good
import Theorems.hex_2e.hex_5f.Thm_Formalism_L2_Col_unipotentActionForms_rational


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (hX : X.Ok)
namespace Formalism.L2.Col
theorem _root_.solution : RowFacts W Ch sel mu hX where
  mtilde_good P := MtildeCSD_good W Ch sel mu hX P _
  mtilde_rat P := MtildeCSD_rat W Ch sel mu hX P _
  mtildeK_good := MtildeKCSD_good W Ch sel mu hX _
  mtildeK_rat := MtildeKCSD_rat W Ch sel mu hX _
  mt_good P j := MtCSD_good W Ch sel mu hX P j _
  mt_rat P j := MtCSD_rat W Ch sel mu hX P j _
  mtK_good j := MtKCSD_good W Ch sel mu hX j _
  mtK_rat j := MtKCSD_rat W Ch sel mu hX j _
  reference_action_good := unipotentActionForms_good W Ch sel mu hX _
  reference_action_rational := unipotentActionForms_rational W Ch sel mu hX _
  reference_action_good_levels j := unipotentActionClassSum_good W Ch sel mu hX j _
  reference_action_rational_levels j := unipotentActionClassSum_rational W Ch sel mu hX j _
  mtildeH_good P := MtildeH_good W Ch hX sel mu P
  mtH_good P j := MtH_good W Ch hX sel mu P j
end Formalism.L2.Col
