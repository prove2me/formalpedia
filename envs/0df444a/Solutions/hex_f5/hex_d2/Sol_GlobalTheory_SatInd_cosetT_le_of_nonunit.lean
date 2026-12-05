-- Prove2me | solution 1 for GlobalTheory.SatInd.cosetT_le_of_nonunit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:52:13.907426+00:00
-- url     : https://prove2.me/submissions/ec5dea2a-e9e3-4c59-8e5c-cb261f01a6fe

import Mathlib
import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_eb.hex_33.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FSatakeC
import Definitions.hex_66.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryTorusUnipotentCosetTransportIff
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd Formalism.UG.P
open GlobalTheory GlobalTheory.SatInd
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.SatInd
theorem _root_.solution {x : K} (h1 : Valued.v x ≤ 1) (h2 : ¬ Valued.v x⁻¹ ≤ 1) (h0 : x ≠ 0) :
    Valued.v x ≤ ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  have hx0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.1 hx0
  rw [map_inv₀, ← hk] at h2
  rw [← hk] at h1 ⊢
  have h2' : ¬ (k⁻¹ : Multiplicative ℤ) ≤ 1 := by
    intro h; apply h2; rw [← WithZero.coe_inv]; exact_mod_cast h
  rw [WithZero.coe_le_coe]
  have : (k⁻¹ : Multiplicative ℤ) = Multiplicative.ofAdd (- Multiplicative.toAdd k) := rfl
  rw [this, ← ofAdd_zero, Multiplicative.ofAdd_le] at h2'
  rw [← ofAdd_toAdd k, Multiplicative.ofAdd_le]
  omega
end GlobalTheory.SatInd
