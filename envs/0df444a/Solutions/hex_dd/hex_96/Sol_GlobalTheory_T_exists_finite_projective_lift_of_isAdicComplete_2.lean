-- Prove2me | solution 2 for GlobalTheory.T.exists_finite_projective_lift_of_isAdicComplete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:57:13.70968+00:00
-- url     : https://prove2.me/submissions/460bfc3c-cb01-44af-b6df-6289c24cc102

import Mathlib
import Definitions.hex_76.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteProjectiveLiftOfIsAdicComplete
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteProjectiveLiftOfIsAdicCompleteStatement
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_f6.hex_9a.Thm_GlobalTheory_BSP_LiftProj_exists_lift
import Theorems.hex_f2.hex_9c.Thm_GlobalTheory_UnramIdem_exists_lift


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
theorem _root_.solution : ∀ (A : Type) [CommRing A] (𝔞 : Ideal A) [IsAdicComplete 𝔞 A] (N : Type) [AddCommGroup N] [Module (A ⧸ 𝔞) N] [Module.Finite (A ⧸ 𝔞) N] [Module.Projective (A ⧸ 𝔞) N], ∃ (P : Type) (_ : AddCommGroup P) (_ : Module A P) (_ : Module.Finite A P) (_ : Module.Projective A P) (u : P →ₛₗ[Ideal.Quotient.mk 𝔞] N), SemiBC u := by
  first | exact @GlobalTheory.BSP.LiftProj.exists_lift | exact GlobalTheory.BSP.LiftProj.exists_lift | (intros; apply GlobalTheory.BSP.LiftProj.exists_lift <;> assumption)
end _root_.GlobalTheory.T
