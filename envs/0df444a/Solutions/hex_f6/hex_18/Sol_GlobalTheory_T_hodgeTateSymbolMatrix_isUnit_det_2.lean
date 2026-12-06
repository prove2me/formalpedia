-- Prove2me | solution 2 for GlobalTheory.T.hodgeTateSymbolMatrix_isUnit_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T17:46:45.539646+00:00
-- url     : https://prove2.me/submissions/643cd53b-1a46-4121-9f35-fdc540e649ec

import Mathlib
import Definitions.hex_42.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateSymbolMatrixIsUnitDet
import Mathlib
import Definitions.hex_b9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordFMemFil
import Definitions.hex_f6.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateSymbolMatrixIsUnitDetStatement
import Theorems.hex_59.hex_a5.Thm_GlobalTheory_HTBasis_colHT_isUnit_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.HTBasis
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (J : Formalism.MainNotions.LocalSituation.ThetaL P AI) {K : FinExt l} {m : ℕ} (u : Fin m → Fin m → P.R.BdR) (k : Fin m → ℤ), (∀ i j, u i j ∈ (P.PD K).Fil (k i)) → (∀ (n : ℤ) (y : Fin m → P.R.BdR), (∀ j, y j ∈ (P.PD K).Fil n) → ∃ f : Fin m → P.R.BdR, (∀ i, f i ∈ (P.PD K).Fil (n - k i)) ∧ y = ∑ i, f i • u i) → LinearIndependent P.R.BdR u → IsUnit (colHT J u k).det := by
  first | (exact @GlobalTheory.HTBasis.colHT_isUnit_det) | (exact GlobalTheory.HTBasis.colHT_isUnit_det) | (intros; apply GlobalTheory.HTBasis.colHT_isUnit_det  <;> assumption)
end _root_.GlobalTheory.T
