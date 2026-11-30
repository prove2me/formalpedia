-- Prove2me | solution 1 for GlobalTheory.TruncDiag.tr_opD_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:35:01.720638+00:00
-- url     : https://prove2.me/submissions/d7e924ee-3018-456c-9954-7b1d4c833bb7

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
import Definitions.hex_94.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRescaleEigenSeriesZero
import Definitions.hex_bf.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfSpan
import Theorems.hex_e1.hex_3d.Thm_GlobalTheory_TruncDiag_rescale_dvd
import Theorems.hex_ef.hex_a9.Thm_GlobalTheory_TruncDiag_tr_eq_zero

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
theorem _root_.solution {F : Type} [Field F] {r m : ℕ} (p : F⟦X⟧) (χ : F) (κ : Fin r → F) (y z : Fin r → F⟦X⟧)
    (h : tr F r m y = tr F r m z) : tr F r m (opD p χ κ y) = tr F r m (opD p χ κ z) := by
  have h' : tr F r m (y - z) = 0 := by rw [map_sub, h, sub_self]
  rw [tr_eq_zero] at h'
  rw [← sub_eq_zero, ← map_sub, ← map_sub, tr_eq_zero]
  intro u
  show (X : F⟦X⟧) ^ m ∣ p⁻¹ * (C (κ u) * rescale χ ((y - z) u) - (y - z) u)
  exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right (rescale_dvd χ m _ (h' u)) _) (h' u)) _
end GlobalTheory.TruncDiag
