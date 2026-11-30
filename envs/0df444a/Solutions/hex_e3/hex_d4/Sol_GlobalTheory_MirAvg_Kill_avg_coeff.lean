-- Prove2me | solution 1 for GlobalTheory.MirAvg.Kill.avg_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:53:06.595464+00:00
-- url     : https://prove2.me/submissions/01f3a9e0-2759-421c-9067-70c1820c911a

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_e6.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentral
import Definitions.hex_a3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentMulMirabolicDetAverageEqZero
import Theorems.hex_00.hex_7a.Thm_GlobalTheory_MirAvg_Kill_coeff_sum_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
open GlobalTheory GlobalTheory.MirAvg GlobalTheory.MirAvg.Kill
variable {G : Type} [Group G] [Fintype G]
namespace GlobalTheory.MirAvg.Kill
theorem _root_.solution (P : G → Prop) [DecidablePred P] (χ : G →* ℂ) (x : G) :
    (avg P χ).coeff x = if P x then χ x else 0 :=
  coeff_sum_single _ x
end GlobalTheory.MirAvg.Kill
