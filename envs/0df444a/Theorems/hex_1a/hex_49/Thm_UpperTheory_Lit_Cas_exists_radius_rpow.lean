-- Prove2me | Theorems.hex_1a.hex_49.Thm_UpperTheory_Lit_Cas_exists_radius_rpow
-- name    : UpperTheory.Lit.Cas.exists_radius_rpow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:14:05.72579+00:00
-- url     : https://prove2.me/theorems/1a49e255-c39f-5d74-a3d6-cc5681c05405
-- title:
--   Cas: exists radius rpow
-- statement:
--   The Cas construction uses the exists radius rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/GlnSuff.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/GlnSuff.lean#L17-L30

import Mathlib
import Definitions.hex_44.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_CasselmanSuffTemp
import Definitions.hex_96.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSpectralOfStrictExponent
import Definitions.hex_40.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientHeckeDecay
import Definitions.hex_2f.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableOfHeckeSpectral
import Definitions.hex_7a.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_GlnSuff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel GlobalTheory.CompanionTheory.CoeffBound
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Cas

theorem UpperTheory.Lit.Cas.exists_radius_rpow {q p : ℝ} (hq : 1 < q) (hp : 2 < p) (a : ℕ) (ha : 0 < a) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ q ^ (-((a : ℝ) / 2)) < ρ ∧ q ^ a * ρ ^ p < 1 := by sorry
