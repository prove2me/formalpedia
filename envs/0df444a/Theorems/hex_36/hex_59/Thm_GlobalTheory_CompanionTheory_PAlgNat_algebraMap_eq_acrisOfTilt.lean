-- Prove2me | Theorems.hex_36.hex_59.Thm_GlobalTheory_CompanionTheory_PAlgNat_algebraMap_eq_acrisOfTilt
-- name    : GlobalTheory.CompanionTheory.PAlgNat.algebraMap_eq_acrisOfTilt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:49:25.650268+00:00
-- url     : https://prove2.me/theorems/365925eb-2fe4-5025-8be1-ad6d220016ef
-- title:
--   PAlg Nat: algebra Map eq acris Of Tilt
-- statement:
--   The PAlg Nat construction uses the algebra Map eq acris Of Tilt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctorialityOfPeriodRingMaps.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctorialityOfPeriodRingMaps.lean#L41-L47

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_d3.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctorialityOfPeriodRingMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PAlgNat
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.PAlgNat.algebraMap_eq_acrisOfTilt (A : PAlg l) (x : Ainf l) :
    algebraMap (Ainf l) (A.Acr 1) x = A.aTo1 (A.s (x.coeff 0)) := by sorry
