-- Prove2me | Theorems.hex_2e.hex_5a.Thm_GlobalTheory_CompanionTheory_RelKill_one_P
-- name    : GlobalTheory.CompanionTheory.RelKill.one_P
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:47:49.306282+00:00
-- url     : https://prove2.me/theorems/2e5a3529-208e-593c-8455-1274383c972e
-- title:
--   Rel Kill: one P
-- statement:
--   The Rel Kill construction uses the one P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupMemRelS.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupMemRelS.lean#L32-L36

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
import Definitions.hex_c6.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LamFamily
import Definitions.hex_17.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AppendCons
import Definitions.hex_cd.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFinsetInf
import Definitions.hex_78.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupMemRelS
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {K : Type} [Field K] {W Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Y}

theorem GlobalTheory.CompanionTheory.RelKill.one_P [CharZero K] [IsClosedImmersion i] (hAR : AffRel) (hQ : Cosieve (On q i)) {V : Y.Opens} {P : ObjectProperty (Thick (smFun Y q))}
    (hP : P = inU q V) {d d' : ℕ} (hc : Nonempty (Coord q V d)) (hc' : Nonempty (Coord (i ≫ q) (i ⁻¹ᵁ V) d')) (b j : ℕ)
    (hj : j ≠ b) : Subsingleton ((RC (G q b) P hQ).H j) := by sorry
