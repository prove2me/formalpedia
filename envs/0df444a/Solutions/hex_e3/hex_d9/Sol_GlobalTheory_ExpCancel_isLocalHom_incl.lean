-- Prove2me | solution 1 for GlobalTheory.ExpCancel.isLocalHom_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T13:48:49.219816+00:00
-- url     : https://prove2.me/submissions/0532752a-20a0-4b1f-af63-a5e58f608057

import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_81.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquareZeroInclusionHomExt
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_a7.hex_56.Thm_GlobalTheory_ExpUniqCh0_incl_apply
import Theorems.hex_c6.hex_b9.Thm_GlobalTheory_SimMb_exists_left_inv
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpCancel
namespace GlobalTheory.ExpCancel
theorem _root_.solution {S : Type} [Field S] {A : Type} [CommRing A] [Algebra S A] [IsLocalRing A]
    (J : Ideal A) [Module Sᵐᵒᵖ J] [IsCentralScalar S J] (hJ : J ^ 2 = ⊥) :
    IsLocalHom (incl (S := S) J hJ).toRingHom := by
  constructor
  intro x hx
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  by_contra h0
  have hf : x.fst = 0 := by
    by_contra hne; exact h0 (isUnit_iff_ne_zero.mpr hne)
  have e : (incl (S := S) J hJ).toRingHom x = (x.snd : A) := by
    show incl (S := S) J hJ x = _
    rw [incl_apply, hf, map_zero, zero_add]
  rw [e] at hx
  have h2 : (x.snd : A) * (x.snd : A) = 0 := mul_coe_eq_zero J hJ x.snd x.snd
  obtain ⟨w, hw⟩ := hx.exists_left_inv
  have : (1 : A) = 0 := by
    calc (1 : A) = (w * w) * ((x.snd : A) * (x.snd : A)) := by
          rw [show (w * w) * ((x.snd : A) * (x.snd : A)) = (w * (x.snd : A)) * (w * (x.snd : A)) by ring, hw, _root_.one_mul]
      _ = 0 := by rw [h2, mul_zero]
  exact one_ne_zero this
end GlobalTheory.ExpCancel
