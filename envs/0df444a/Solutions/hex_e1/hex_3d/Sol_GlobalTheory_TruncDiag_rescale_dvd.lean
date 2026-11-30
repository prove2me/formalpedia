-- Prove2me | solution 1 for GlobalTheory.TruncDiag.rescale_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:43:34.579686+00:00
-- url     : https://prove2.me/submissions/a45b8ae0-f657-42ef-9da8-28392fad9a5b

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
import Definitions.hex_94.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRescaleEigenSeriesZero
import Definitions.hex_bf.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.SenLines GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen TensorProduct
open GlobalTheory GlobalTheory.TruncDiag
namespace GlobalTheory.TruncDiag
theorem _root_.solution {F : Type} [Field F] (χ : F) (m : ℕ) (y : F⟦X⟧) (hy : (X : F⟦X⟧) ^ m ∣ y) :
    (X : F⟦X⟧) ^ m ∣ rescale χ y := by
  obtain ⟨d, rfl⟩ := hy
  exact ⟨C χ ^ m * rescale χ d, by rw [map_mul, map_pow, rescale_X]; ring⟩
end GlobalTheory.TruncDiag
