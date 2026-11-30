-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.hypTT_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:19:30.022663+00:00
-- url     : https://prove2.me/submissions/34fbc1ec-b2cf-403c-bfcc-4f59c44adaa4

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_cc.hex_cc.Thm_Formalism_MainNotions_S_T_mod
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.MainNotions.UniformConstantsAndStatements ValuativeRel IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution (u u' : D.what₂.Word) : HypTT D u u' := by
  have hg0 := (D.host.g_prime 0).two_le
  have hg1 := (D.host.g_prime 1).two_le
  set G := D.host.g 0 * D.host.g 1 with hG
  have hG4 : 4 ≤ G := by nlinarith
  have hGG : 1 < G ^ 2 := by nlinarith
  have t1 := T_mod D u
  have t2 := T_mod D u'
  rw [Nat.mod_eq_of_lt hGG] at t1 t2
  have p1 := (D.mem u).A.T_prime
  have p2 := (D.mem u').A.T_prime
  have three : ∀ T : ℕ, T.Prime → T % G ^ 2 = 1 → 3 ≤ T := by
    intro T hT hm
    by_contra h3
    have : T < 3 := by omega
    interval_cases T
    · exact Nat.not_prime_zero hT
    · exact Nat.not_prime_one hT
    · rw [Nat.mod_eq_of_lt (by nlinarith)] at hm; omega
  refine ⟨p1, p2, three _ p1 t1, three _ p2 t2, ?_⟩
  have hm : (D.mem u).A.T ≡ (D.mem u').A.T [MOD G ^ 2] := by
    unfold Nat.ModEq; rw [t1, t2]
  have hm' : (D.mem u).A.T ≡ (D.mem u').A.T [MOD G] := Nat.ModEq.of_dvd (Dvd.intro_left _ (sq G).symm) hm
  exact Int.natCast_modEq_iff.2 hm'
end Formalism.MainNotions.SchurRelationsDiscreteSeries
