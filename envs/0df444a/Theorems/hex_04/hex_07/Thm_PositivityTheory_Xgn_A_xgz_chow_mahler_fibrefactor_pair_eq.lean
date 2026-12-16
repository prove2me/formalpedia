-- Prove2me | Theorems.hex_04.hex_07.Thm_PositivityTheory_Xgn_A_xgz_chow_mahler_fibrefactor_pair_eq
-- name    : PositivityTheory.Xgn.A_xgz_chow_mahler_fibrefactor.pair_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:40:16.286658+00:00
-- url     : https://prove2.me/theorems/0407755e-c962-5635-8c9b-1e351dd309d4
-- title:
--   A xgz chow mahler fibrefactor: pair eq
-- statement:
--   The A xgz chow mahler fibrefactor construction uses the pair eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XXgzChowMahlerFibrefactor.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XXgzChowMahlerFibrefactor.lean#L10-L15

import Mathlib
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_44.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChowFormSpecializationProportionalStatement
import Definitions.hex_a9.hex_df.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XXgzChowMahlerFibrefactor
import Theorems.hex_4d.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_pair_eq_08125051a48e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_xgz_chow_mahler_fibrefactor

theorem PositivityTheory.Xgn.A_xgz_chow_mahler_fibrefactor.pair_eq {n : ℕ} (h : HermNorm n) (p : Fin n → ℂ) (y : EuclideanSpace ℂ (Fin n)) :
    ∑ j, ((h.mat)⁻¹ *ᵥ p) j * h.pointOf y j = ∑ j, p j * y j := by sorry
