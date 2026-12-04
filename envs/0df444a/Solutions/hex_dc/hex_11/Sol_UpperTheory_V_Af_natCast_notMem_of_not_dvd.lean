-- Prove2me | solution 1 for UpperTheory.V.Af.natCast_notMem_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:17:31.447429+00:00
-- url     : https://prove2.me/submissions/32454ef8-22c6-4d4a-98c6-76b22a05aaf5

import Mathlib
import Definitions.hex_26.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsoOfFrob
import Definitions.hex_af.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CountSys

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Af
open NumberField IsDedekindDomain
namespace UpperTheory.V.Af
theorem _root_.solution {F : Type} [Field F] [NumberField F] {p M : ℕ} (hp : p.Prime)
    {w : HeightOneSpectrum (𝓞 F)} (hw : (p : 𝓞 F) ∈ w.asIdeal) (hM : ¬ p ∣ M) : (M : 𝓞 F) ∉ w.asIdeal := by
  intro hMw
  have hcop : Nat.Coprime p M := (Nat.Prime.coprime_iff_not_dvd hp).mpr hM
  have h := Nat.gcd_eq_gcd_ab p M
  rw [Nat.Coprime.gcd_eq_one hcop] at h
  have h1 : (1 : 𝓞 F) = (p : 𝓞 F) * (Nat.gcdA p M : 𝓞 F) + (M : 𝓞 F) * (Nat.gcdB p M : 𝓞 F) := by
    have h' := congrArg (Int.cast : ℤ → 𝓞 F) h
    push_cast at h'
    exact h'
  have hone : (1 : 𝓞 F) ∈ w.asIdeal := by
    rw [h1]
    exact w.asIdeal.add_mem (Ideal.mul_mem_right _ _ hw) (Ideal.mul_mem_right _ _ hMw)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hone)
end UpperTheory.V.Af
