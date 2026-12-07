-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphStd.isStd_psiF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:01:21.021741+00:00
-- url     : https://prove2.me/submissions/5de0cc1b-fbf9-48ad-9f36-e8d27df25283

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Definitions.hex_45.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AddCharConductorInv
import Theorems.hex_e8.hex_10.Thm_GlobalTheory_CompanionTheory_RankinQ_isStd_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphStd
namespace GlobalTheory.CompanionTheory.SphStd
theorem _root_.solution (v : Ad3.Pl) : Ad3.IsStd (Ad3.GP.psiF v) :=
  GlobalTheory.CompanionTheory.RankinQ.isStd_local v
end GlobalTheory.CompanionTheory.SphStd
