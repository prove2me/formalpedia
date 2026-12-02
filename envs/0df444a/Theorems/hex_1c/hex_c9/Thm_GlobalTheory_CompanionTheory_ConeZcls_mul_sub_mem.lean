-- Prove2me | Theorems.hex_1c.hex_c9.Thm_GlobalTheory_CompanionTheory_ConeZcls_mul_sub_mem
-- name    : GlobalTheory.CompanionTheory.ConeZcls.mul_sub_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:40:39.921405+00:00
-- url     : https://prove2.me/theorems/1cc9e026-c71d-5cfb-999b-bc7124e5e11d
-- title:
--   Cone Zcls: mul sub mem
-- statement:
--   The Cone Zcls construction uses the mul sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeCocycleClassIndependent.lean#L158-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeCocycleClassIndependent.lean#L158-L163

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_6e.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicative
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZcls
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}

theorem GlobalTheory.CompanionTheory.ConeZcls.mul_sub_mem (T : Thick (smFun X q)) (a b : T.Bˣ) (ha : (a : T.B) - 1 ∈ T.J) (hb : (b : T.B) - 1 ∈ T.J) :
    ((a * b : T.Bˣ) : T.B) - 1 ∈ T.J := by sorry
