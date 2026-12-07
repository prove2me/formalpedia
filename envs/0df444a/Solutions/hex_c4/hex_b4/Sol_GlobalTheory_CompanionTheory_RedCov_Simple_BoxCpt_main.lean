-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedCov.Simple.BoxCpt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:46:46.212144+00:00
-- url     : https://prove2.me/submissions/a654c212-f67c-4aa0-8675-fbd076cc7a5d

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
import Definitions.hex_41.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicBoxCompact
import Theorems.hex_c5.hex_51.Thm_GlobalTheory_CompanionTheory_RedCov_Simple_BoxCpt_isCompact_boxF_one
import Theorems.hex_cc.hex_5a.Thm_GlobalTheory_CompanionTheory_RedCov_Simple_BoxCpt_isCompact_boxE_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple GlobalTheory.CompanionTheory.RedCov.Simple.BoxCpt
namespace GlobalTheory.CompanionTheory.RedCov.Simple.BoxCpt
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
    IsCompact (boxF F 1) ∧ IsCompact (boxE F E 1) := by
  intro F E _ _ _ _ _
  exact ⟨isCompact_boxF_one F, isCompact_boxE_one F E⟩
end GlobalTheory.CompanionTheory.RedCov.Simple.BoxCpt
