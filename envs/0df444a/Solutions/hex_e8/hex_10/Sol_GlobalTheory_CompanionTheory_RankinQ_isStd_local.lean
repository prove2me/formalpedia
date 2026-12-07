-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinQ.isStd_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:31:45.16427+00:00
-- url     : https://prove2.me/submissions/10cb7e15-4711-4463-9afd-3f98162a4fc1

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_79.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdUniformizerEqOne
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Theorems.hex_5b.hex_cd.Thm_GlobalTheory_CompanionTheory_RankinQ_differentIdeal_rat
import Theorems.hex_4d.hex_af.Thm_GroundTheory_Global_addCharConductor_localAdelicChar
import Theorems.hex_31.hex_f4.Thm_GroundTheory_Global_continuous_localAdelicChar
import Theorems.hex_2e.hex_d0.Thm_GroundTheory_Global_localAdelicChar_ne_one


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
theorem _root_.solution (v : Pl) : IsStd (localAdelicChar ℚ v) := by
  refine ⟨continuous_localAdelicChar v, localAdelicChar_ne_one v, ?_⟩
  rw [addCharConductor_localAdelicChar, differentExp, differentIdeal_rat, FractionalIdeal.coeIdeal_top,
    FractionalIdeal.count_one, neg_zero]
end GlobalTheory.CompanionTheory.RankinQ
