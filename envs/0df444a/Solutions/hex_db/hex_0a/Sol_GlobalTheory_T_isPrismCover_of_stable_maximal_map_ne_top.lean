-- Prove2me | solution 1 for GlobalTheory.T.isPrismCover_of_stable_maximal_map_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:58:36.257274+00:00
-- url     : https://prove2.me/submissions/59c4eca2-8c5c-4f8d-85ae-6a180adb3b53

import Mathlib
import Definitions.hex_02.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPrismCoverOfStableMaximalMapNeTop
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPrismCoverOfStableMaximalMapNeTopStatement
import Theorems.hex_51.hex_8e.Thm_GlobalTheory_BSP_cover_of_stable_of_map_ne_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (R : Type) [CommRing R] (B C : Obj l R) (h : Hom B C), Stable h → (∀ 𝔪 : Ideal B.A, 𝔪.IsMaximal → 𝔪.map h.f ≠ ⊤) → Cover h := by
  first | exact @GlobalTheory.BSP.cover_of_stable_of_map_ne_top | exact GlobalTheory.BSP.cover_of_stable_of_map_ne_top | (intros; apply GlobalTheory.BSP.cover_of_stable_of_map_ne_top <;> assumption)
end _root_.GlobalTheory.T
