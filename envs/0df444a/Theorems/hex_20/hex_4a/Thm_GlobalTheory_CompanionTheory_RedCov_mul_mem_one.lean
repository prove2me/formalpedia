-- Prove2me | Theorems.hex_20.hex_4a.Thm_GlobalTheory_CompanionTheory_RedCov_mul_mem_one
-- name    : GlobalTheory.CompanionTheory.RedCov.mul_mem_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:01.190071+00:00
-- url     : https://prove2.me/theorems/204a4784-55c2-5c0b-864b-a3968c456206
-- title:
--   Red Cov: mul mem one
-- statement:
--   The Red Cov construction uses the mul mem one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitarySiegelDomainExists.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitarySiegelDomainExists.lean#L31-L41

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_8c.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryAdelicIwasawaStatement
import Definitions.hex_78.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicRationalCompactStatement
import Definitions.hex_ef.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRankStatement
import Definitions.hex_08.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitarySendsIsotropicStatement
import Definitions.hex_f5.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitaryWittExtensionStatement
import Definitions.hex_22.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicScalesIsotropicStatement
import Definitions.hex_d2.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNearMinimalVectorStatement
import Definitions.hex_2b.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionTheoryHeightBoundStatement
import Definitions.hex_e3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionTheoryLowerBoundStatement
import Definitions.hex_c3.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySiegelDomainExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal Pointwise
open GlobalTheory.CompanionTheory.RedCov
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}

theorem GlobalTheory.CompanionTheory.RedCov.mul_mem_one (h : IsCMExt F E σ) (hJ : IsHermND σ J) {X Y : Matrix (Fin n) (Fin r) E} (hW : IsWittFrame σ J X Y)
    {a : (Fin r → ℝ) → GAd σ J} (ha : IsTorus σ J X Y a) {p q : GAd σ J} (hp : p ∈ minParOne σ J X)
    (hq : q ∈ minParOne σ J X) : p * q ∈ minParOne σ J X := by sorry
