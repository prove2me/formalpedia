-- Prove2me | Theorems.hex_25.hex_84.Thm_GlobalTheory_CompanionTheory_ScalarTwist_scalarBy_nu
-- name    : GlobalTheory.CompanionTheory.ScalarTwist.scalarBy_nu
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:03:52.10845+00:00
-- url     : https://prove2.me/theorems/25840d06-d215-5787-911b-51fd7a6969de
-- title:
--   Scalar Twist: scalar By nu
-- statement:
--   The Scalar Twist construction uses the scalar By nu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralCharacterTwistPowDegree.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralCharacterTwistPowDegree.lean#L21-L29

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_da.hex_75.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_TemperedProducts_CentredSegSqInt
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_a5.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterTwistPowDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ScalarTwist

theorem GlobalTheory.CompanionTheory.ScalarTwist.scalarBy_nu (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (x : IrrGL k) (t : kˣ) (c s : ℂ) (h : Zl.ScalarBy x t c) :
    Zl.ScalarBy (x.nu s) t (c * ((absPow k s t : ℂˣ) : ℂ) ^ x.1) := by sorry
