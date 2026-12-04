-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.BackProof.back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:08:13.002885+00:00
-- url     : https://prove2.me/submissions/e6e1d36c-c8b7-491d-bd6d-d556e4b965fe

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
import Theorems.hex_d1.hex_97.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_om_scalar
import Theorems.hex_71.hex_28.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_scal_before
import Theorems.hex_b8.hex_33.Thm_GlobalTheory_T_CayleyHamiltonHk
import Theorems.hex_fc.hex_cd.Thm_GlobalTheory_T_HeckeNonVanishing
import Theorems.hex_96.hex_a9.Thm_GlobalTheory_T_QuantumDeterminantTensor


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
variable {n : ℕ} {X : GMod n} {χ : Fin n → ℂ} {s : Fin n}
namespace GlobalTheory.CompanionTheory.RgExhHecke.BackProof
theorem _root_.solution : Back := by
  intro n X χ s hX hfree hS
  exact ⟨scal_before GlobalTheory.T.QuantumDeterminantTensor GlobalTheory.T.CayleyHamiltonHk GlobalTheory.T.HeckeNonVanishing hX hfree hS,
    om_scalar GlobalTheory.T.QuantumDeterminantTensor hS hfree⟩
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof
