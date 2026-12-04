-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.BackProof.isRes_ofFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:08:56.101673+00:00
-- url     : https://prove2.me/submissions/8c549403-9480-4148-bbc3-55d6c241a271

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
import Theorems.hex_a0.hex_60.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isRes_one
import Theorems.hex_cc.hex_cf.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsRes_mul
import Theorems.hex_33.hex_ce.Thm_GlobalTheory_CompanionTheory_RgExhHecke_CayleyOm_PolF_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism.REAL (GlRel qdet qminor Tm)
open Formalism.QuantumDeterminants (capP)
open CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhHecke GlobalTheory.CompanionTheory.RgExhHecke.BackProof
variable {M : Type} [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M}
namespace GlobalTheory.CompanionTheory.RgExhHecke.BackProof
theorem _root_.solution : ∀ (t : ℕ) (F : Fin t → Module.End ℂ M) (G : Fin t → Module.End ℂ S),
    (∀ k, IsRes S (F k) (G k)) → IsRes S (List.ofFn F).prod (List.ofFn G).prod := by
  intro t
  induction t with
  | zero => intro F G _; simpa using isRes_one
  | succ t ih =>
    intro F G h
    simpa [List.ofFn_succ] using (h 0).mul (ih _ _ fun k => h k.succ)
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof
