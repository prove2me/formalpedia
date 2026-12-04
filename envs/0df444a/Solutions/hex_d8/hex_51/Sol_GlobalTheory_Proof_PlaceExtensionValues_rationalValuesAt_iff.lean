-- Prove2me | solution 1 for GlobalTheory.Proof.PlaceExtensionValues.rationalValuesAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:04:34.529367+00:00
-- url     : https://prove2.me/submissions/39aa7d71-ac98-4e5b-9014-74ea17817e35

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ee.hex_63.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RationalFormValues
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Theorems.hex_83.hex_69.Thm_GlobalTheory_Proof_PlaceExtensionValues_placeEx_of_valuesIn
import Theorems.hex_9c.hex_72.Thm_GlobalTheory_Proof_PlaceExtensionValues_valuesIn_iff_forall_reps
import Theorems.hex_ef.hex_bc.Thm_GlobalTheory_Proof_PlaceExtensionValues_rationalValuesAt_iff_pins

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.PlaceExtensionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.FWT
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m) (t : T)
  {K' : Type} [Field K'] {σ' : K' →+* ℂ}
variable (c' : VsV D i K' →ₛₗ[σ'] (R.cV i).W)
variable {R i t c'}
variable {gramR : Matrix (Fin D.sp.X'.rank) (Fin D.sp.X'.rank) D.host.E}
  {c0R : VV D.what₂.LL (fun τ => Bridge.lamRdef (Ptw D) τ) →ₛₗ[D.what₂.embLL] R.cX.coef.W}
  {c0L : ∀ i : Fin D.R.m, VsV D i D.what₂.LL →ₛₗ[D.what₂.embLL] (R.cV i).coef.W} {jL : D.what₂.LL →+* K'}
variable (R)
namespace GlobalTheory.Proof.PlaceExtensionValues
theorem _root_.solution : RationalValuesAt R ↔ PlaceAt R := by
  rw [rationalValuesAt_iff_pins]
  exact ⟨fun H i K' _ jL σ' c' hp t Cl _ h _ _ _ => placeEx_of_valuesIn R i t c' (H i K' jL σ' c' hp t) h,
    fun H i K' _ jL σ' c' hp t => (valuesIn_iff_forall_reps R i t c').2 fun Cl _ h hr => H i K' jL σ' c' hp t Cl h _ le_rfl hr⟩
end GlobalTheory.Proof.PlaceExtensionValues
