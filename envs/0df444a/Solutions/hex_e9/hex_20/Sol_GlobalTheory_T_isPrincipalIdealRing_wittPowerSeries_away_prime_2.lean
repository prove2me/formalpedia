-- Prove2me | solution 2 for GlobalTheory.T.isPrincipalIdealRing_wittPowerSeries_away_prime
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:07:17.959105+00:00
-- url     : https://prove2.me/submissions/ea2f156e-7d7f-42e5-baa6-0a7453f252d5

import Mathlib
import Definitions.hex_7d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPrincipalIdealRingWittPowerSeriesAwayPrime
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPrincipalIdealRingWittPowerSeriesAwayPrimeStatement
import Theorems.hex_97.hex_dc.Thm_GlobalTheory_BSP_isPrincipalIdealRing_away_l
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K), IsPrincipalIdealRing (Localization.Away (l : bk.S)) := by
  first
  | exact GlobalTheory.BSP.isPrincipalIdealRing_away_l
  | (intros; exact GlobalTheory.BSP.isPrincipalIdealRing_away_l)
  | (apply GlobalTheory.BSP.isPrincipalIdealRing_away_l <;> first | assumption | infer_instance)
