-- Prove2me | solution 1 for GlobalTheory.T.isPrincipalIdealRing_wittPowerSeries_away_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:42:41.194209+00:00
-- url     : https://prove2.me/submissions/53963ac9-cc84-47f9-9bc8-e95cbba99142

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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K), IsPrincipalIdealRing (Localization.Away (l : bk.S)) := by
  first | exact @GlobalTheory.BSP.isPrincipalIdealRing_away_l | exact GlobalTheory.BSP.isPrincipalIdealRing_away_l | (intros; apply GlobalTheory.BSP.isPrincipalIdealRing_away_l <;> assumption)
end _root_.GlobalTheory.T
