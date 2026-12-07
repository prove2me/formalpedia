-- Prove2me | solution 1 for GlobalTheory.BSP.LinFrob.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:32:39.017051+00:00
-- url     : https://prove2.me/submissions/3befc591-6eb1-4633-9976-7094b2714653

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrismCoverReceivingBreuilKisinStatement
import Definitions.hex_44.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHomEisensteinSpanAndNonZeroDivisorStatement
import Definitions.hex_be.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismCoverInjectiveAndDescentStatement
import Definitions.hex_fc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteProjectiveModuleElementDescentEqualizerStatement
import Definitions.hex_bb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveAndRangeOfPrismCoverStatement
import Definitions.hex_f7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearizedFrobeniusInvertibleUpToPow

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
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.LinFrob
open scoped Matrix
variable {A B M N : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  {f : A →+* B} {u : M →ₛₗ[f] N}
namespace GlobalTheory.BSP.LinFrob
theorem _root_.solution {C P : Type} [CommRing C] [AddCommGroup P] [Module C P] (h : SemiBC u) (τ : B →+* C)
    (w : M →+ P) (hw : ∀ (a : A) x, w (a • x) = τ (f a) • w x) :
    ∃ κ : N →ₛₗ[τ] P, ∀ x, κ (u x) = w x := by
  letI : Module B P := Module.compHom P τ
  obtain ⟨W, hW, -⟩ := h P { toFun := w, map_add' := w.map_add, map_smul' := fun a x => hw a x }
  exact ⟨{ toFun := W, map_add' := W.map_add, map_smul' := fun b y => W.map_smul b y }, hW⟩
end GlobalTheory.BSP.LinFrob
