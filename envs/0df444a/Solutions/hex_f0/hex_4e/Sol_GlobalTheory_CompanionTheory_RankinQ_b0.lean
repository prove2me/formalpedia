-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinQ.b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:14:13.480198+00:00
-- url     : https://prove2.me/submissions/7a5e1ae8-33cd-4689-b739-fa585d828899

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_79.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdUniformizerEqOne
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Theorems.hex_7d.hex_cc.Thm_GlobalTheory_CompanionTheory_RankinQ_pOf_prime
import Theorems.hex_10.hex_83.Thm_GlobalTheory_CompanionTheory_RankinQ_ord_pOf
import Theorems.hex_2e.hex_b5.Thm_GlobalTheory_CompanionTheory_RankinQ_residueCard_Qv
import Theorems.hex_e8.hex_10.Thm_GlobalTheory_CompanionTheory_RankinQ_isStd_local
import Theorems.hex_63.hex_d4.Thm_GlobalTheory_CompanionTheory_RankinQ_isUnit1_localChar
import Theorems.hex_85.hex_1f.Thm_GlobalTheory_CompanionTheory_RankinQ_pOf_injective
import Theorems.hex_22.hex_d4.Thm_GlobalTheory_CompanionTheory_RankinQ_pOf_surjective
import Theorems.hex_76.hex_fe.Thm_GlobalTheory_CompanionTheory_RankinQ_ord_natCast
import Theorems.hex_8b.hex_5d.Thm_GlobalTheory_CompanionTheory_RankinQ_finite_not_integral
import Theorems.hex_0e.hex_5a.Thm_GlobalTheory_CompanionTheory_RankinQ_adelic_GL2_ext_of_local_components
import Theorems.hex_1a.hex_64.Thm_GlobalTheory_CompanionTheory_RankinQ_exists_isLoc2
import Theorems.hex_49.hex_1d.Thm_GlobalTheory_CompanionTheory_RankinQ_exists_isUn
import Theorems.hex_dd.hex_55.Thm_GlobalTheory_CompanionTheory_RankinQ_exists_isK
import Theorems.hex_0d.hex_62.Thm_GlobalTheory_CompanionTheory_RankinQ_exists_local_data

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinQ
namespace GlobalTheory.CompanionTheory.RankinQ
theorem _root_.solution : B0 :=
  ⟨fun v => ⟨isStd_local v, residueCard_Qv v, pOf_prime v, ord_pOf v, ord_natCast v, exists_isLoc2 v,
      fun c => isUnit1_localChar c v⟩,
    pOf_injective, pOf_surjective, adelic_GL2_ext_of_local_components, exists_isUn, exists_isK, finite_not_integral, exists_local_data⟩
end GlobalTheory.CompanionTheory.RankinQ
