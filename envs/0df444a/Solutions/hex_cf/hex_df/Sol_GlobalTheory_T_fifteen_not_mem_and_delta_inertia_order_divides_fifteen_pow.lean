-- Prove2me | solution 1 for GlobalTheory.T.fifteen_not_mem_and_delta_inertia_order_divides_fifteen_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:49:28.621985+00:00
-- url     : https://prove2.me/submissions/d21f7238-8306-4a3f-8e3d-1db7e188b095

import Mathlib
import Definitions.hex_ff.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FifteenNotMemAndDeltaInertiaOrderDividesFifteenP
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_38.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FifteenNotMemAndDeltaInertiaOrderDividesFifteenPStatement
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_da.hex_f8.Thm_GlobalTheory_Member_DeltaTame_delta_tame_and_15


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (T : TwR D.LL0 D.nd) (i : T.Tw) (P : PlE D.host), P ∈ T.pD i →
    ((15 : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal ∧ ∀ A : ValuationSubring D.nd.Om, IsPlaceOver A P → ∀ σ ∈ Ine (F := D.host.E) A,
      ∃ N : ℕ, T.delta i σ ^ (15 ^ N) = 1 := by
  first | exact @GlobalTheory.Member.DeltaTame.delta_tame_and_15 | exact GlobalTheory.Member.DeltaTame.delta_tame_and_15 | (intros; apply GlobalTheory.Member.DeltaTame.delta_tame_and_15 <;> assumption)
end _root_.GlobalTheory.T
