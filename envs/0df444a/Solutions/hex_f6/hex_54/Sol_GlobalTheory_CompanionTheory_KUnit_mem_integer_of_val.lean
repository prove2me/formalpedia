-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KUnit.mem_integer_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:49.188118+00:00
-- url     : https://prove2.me/submissions/2a2f4a5e-8977-47ed-ad79-03458a29e26a

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_f1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalUnitIntegralAlmostEverywhere
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_bf.hex_82.Thm_GroundTheory_Global_mem_valuationInteger_iff
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KUnit
namespace GlobalTheory.CompanionTheory.KUnit
theorem _root_.solution (K : Type) [Field K] [NumberField K] (w : PlK K) {k : K}
    (h : ¬ 1 < w.valuation K k) : algebraMap K (Kv K w) k ∈ 𝒪[Kv K w] := by
  have hmem : algebraMap K (Kv K w) k ∈ w.adicCompletionIntegers K := by
    have e : Valued.v (algebraMap K (w.adicCompletion K) k) = w.valuation K k :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w k
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    exact e.le.trans (not_lt.1 h)
  exact (mem_valuationInteger_iff w _).2 hmem
end GlobalTheory.CompanionTheory.KUnit
