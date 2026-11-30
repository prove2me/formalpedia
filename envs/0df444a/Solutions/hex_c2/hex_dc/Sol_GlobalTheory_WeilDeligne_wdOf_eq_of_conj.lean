-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.wdOf_eq_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:35:57.86027+00:00
-- url     : https://prove2.me/submissions/2efb3064-8d1c-47bf-8746-733608766214

import Mathlib
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_45.hex_91.Thm_GlobalTheory_WeilDeligne_wdOf_of_not
import Theorems.hex_c0.hex_0b.Thm_GlobalTheory_WeilDeligne_IsWDOf_of_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {t : Ine (F := E) A →* Multiplicative ℤ_[l]} {r : G E Ω →* GL n (Qbar l)}
  {N : Matrix n n (Qbar l)} {φ : Weil h} {ι : Qbar l ≃+* ℂ}
  (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal)
namespace GlobalTheory.WeilDeligne
theorem _root_.solution {r' : G E Ω →* GL n (Qbar l)} (P : GL n (Qbar l))
    (hP : ∀ g : Weil h, P * r g = r' g * P) : wdOf h hl ι r = wdOf h hl ι r' := by
  by_cases H : ∃ x : WD h, IsWDOf ι r x
  · obtain ⟨x, hx⟩ := H
    rw [hx.wdOf_eq hl, (hx.of_conj hl P hP).wdOf_eq hl]
  · rw [wdOf_of_not hl H, wdOf_of_not hl]
    rintro ⟨x, hx⟩
    exact H ⟨x, hx.of_conj hl P⁻¹ fun g => by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hP, mul_inv_cancel_right]⟩
end GlobalTheory.WeilDeligne
