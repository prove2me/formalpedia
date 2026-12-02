-- Prove2me | solution 1 for Formalism.IndefR.NX.card_residue_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:09:08.602423+00:00
-- url     : https://prove2.me/submissions/9c4b4fc3-dcfe-47f0-9626-258d875b5d80

import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
import Theorems.hex_28.hex_1b.Thm_Formalism_IndefR_NX_primesOver_eq_places

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.IndefR.NX
theorem _root_.solution (g : ℕ) (hg : g.Prime) (w : HeightOneSpectrum (𝓞 E))
    (hsplit : ({v : HeightOneSpectrum (𝓞 E) | ((g : ℕ) : 𝓞 E) ∈ v.asIdeal}).ncard = Module.finrank ℚ E)
    (hw : ((g : ℕ) : 𝓞 E) ∈ w.asIdeal) : Nat.card (𝓞 E ⧸ w.asIdeal) = g := by
  classical
  have : Fact g.Prime := ⟨hg⟩
  set p : Ideal ℤ := Ideal.span {(g : ℤ)} with hp_def
  have : p.IsMaximal := Int.ideal_span_isMaximal_of_prime g
  have hfin : ({v : HeightOneSpectrum (𝓞 E) | ((g : ℕ) : 𝓞 E) ∈ v.asIdeal}).Finite := by
    apply Set.finite_of_ncard_pos
    rw [hsplit]; exact Module.finrank_pos
  have hinj : Function.Injective (fun v : HeightOneSpectrum (𝓞 E) => v.asIdeal) :=
    fun a b h => HeightOneSpectrum.ext h
  have hPO := primesOver_eq_places (E := E) g
  have hfin' : (p.primesOver (𝓞 E)).Finite := by rw [hPO]; exact hfin.image _
  let _ : Fintype (p.primesOver (𝓞 E)) := hfin'.fintype
  have hcard : Fintype.card (p.primesOver (𝓞 E)) = Module.finrank ℚ E := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card', hPO, Set.ncard_image_of_injective _ hinj, hsplit]
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 E)
  rw [NumberField.RingOfIntegers.rank] at hsum
  have hle : ∀ q ∈ (Finset.univ : Finset (p.primesOver (𝓞 E))),
      (1 : ℕ) ≤ q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
    intro q _
    have := q.2.1
    exact Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Ideal.ramificationIdx_pos q.1 ℤ).ne' (Ideal.inertiaDeg_pos q.1 ℤ).ne')
  have hones : ∑ q : p.primesOver (𝓞 E), (1 : ℕ) =
      ∑ q : p.primesOver (𝓞 E), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, hcard]
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hones
  have hwmem : w.asIdeal ∈ p.primesOver (𝓞 E) := by
    rw [hPO]; exact ⟨w, hw, rfl⟩
  have h1 := hall ⟨w.asIdeal, hwmem⟩ (Finset.mem_univ _)
  have hf : w.asIdeal.inertiaDeg ℤ = 1 := Nat.eq_one_of_mul_eq_one_left h1.symm
  have : w.asIdeal.LiesOver p := hwmem.2
  have hpow := Ideal.pow_inertiaDeg g w.asIdeal
  rw [hf, pow_one, Ideal.absNorm_apply, Submodule.cardQuot_apply] at hpow
  exact hpow.symm
end Formalism.IndefR.NX
