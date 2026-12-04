-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.BackProof.no_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:34:00.269484+00:00
-- url     : https://prove2.me/submissions/17db5f85-8e8c-42b4-825b-d736d730e23a

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
import Theorems.hex_8f.hex_4c.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_capelliPoly_add_single
import Theorems.hex_55.hex_a7.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_star
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_eig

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
theorem _root_.solution (hQ : QdetTens) (hS : ScalChar (step X (χ s)) (χ + Pi.single s 1))
    (hfree : ∀ r, χ r ≠ χ s + 1) (f h : Fin n → X.V) (hf : f ∈ stepSub X (χ s))
    (hh : h ∈ stepSub X (χ s)) (e1 : om X h = (χ s - cn n) • h)
    (e2 : om X f = (χ s - cn n) • f + h) : h = 0 := by
  funext i
  have st := star hQ hS (-χ s - 1) f hf i
  have ei : om X f i = (χ s - cn n) • f i + h i := by rw [e2]; rfl
  have z : capP (χ + Pi.single s 1) (-χ s - 1) = 0 := by
    rw [capelliPoly_add_single]
    have : -χ s - 1 + χ s + 1 = 0 := by ring
    rw [this, zero_mul]
  have e3 : (-χ s - 1 + cn n + 1) • f i + om X f i = h i := by
    rw [ei, ← add_assoc, ← add_smul]
    have : -χ s - 1 + cn n + 1 + (χ s - cn n) = 0 := by ring
    rw [this, zero_smul, zero_add]
  rw [e3, z, zero_smul, eig hQ hS h hh e1 i] at st
  have nz : capP χ (-χ s - 1) ≠ 0 := by
    unfold capP
    refine Finset.prod_ne_zero_iff.2 fun t _ h0 => hfree t ?_
    linear_combination h0
  simpa [nz] using st.symm
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof
