-- Prove2me | solution 1 for UpperTheory.V.Odd.stickBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:55.684002+00:00
-- url     : https://prove2.me/submissions/5e681e2f-776e-4823-adcd-4e3eb3d9ee51

import Definitions.hex_37.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_KillPow
import Definitions.hex_81.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_LenPow
import Definitions.hex_85.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_Imports
import Definitions.hex_24.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActEx
import Definitions.hex_40.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActFacts
import Definitions.hex_3a.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ProdVal
import Definitions.hex_3b.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_AtPrime
import Definitions.hex_29.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_DegExistsLift
import Mathlib
import Definitions.hex_b6.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ThmBcOfPsiBound
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_bb.hex_fc.Thm_UpperTheory_V_Odd_gen
import Theorems.hex_24.hex_5d.Thm_UpperTheory_V_Odd_killPow
import Theorems.hex_31.hex_23.Thm_UpperTheory_V_Odd_lenPow
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd
namespace UpperTheory.V.Odd
private theorem stick_of (hK : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (N : ℕ), 0 < N → Nonempty (E →ₐ[ℚ] CyclotomicField N ℚ) → ∀ (l : ℕ) [Fact l.Prime] (D : LData E Ω l), Procyc E Ω l → ∀ e : ℕ, 1 ≤ e → ∃ r : ℕ, (r : ℝ) * Real.log l ≤ C * Module.finrank ℚ E * (e + 1) * Real.log ((e : ℝ) * l * N) ∧ ∀ x ∈ ShaMinus D e, (l : ℤ_[l]) ^ r • x = 0) (hL : ∀ (R X : Type) [CommRing R] [AddCommGroup X] [Module R X] (P : Submodule R X) (a : R) (r : ℕ), (∀ x ∈ P, a ^ r • x = 0) → Module.length R P ≤ r * Module.length R (Submodule.torsionBy R X a)) (hG : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (N : ℕ), 0 < N → Nonempty (E →ₐ[ℚ] CyclotomicField N ℚ) → ∀ (l : ℕ) [Fact l.Prime] (D : LData E Ω l) (e : ℤ), ∃ g : ℕ, Module.length ℤ_[l] (Submodule.torsionBy ℤ_[l] (H1 (qzTw D e)) (l : ℤ_[l])) ≤ g ∧ (g : ℝ) ≤ 8 * l * Module.finrank ℚ E * Real.log ((l : ℝ) * N)) : ∃ C : ℝ, 0 ≤ C ∧ StickBound C := by
  obtain ⟨C, hC, hK⟩ := hK
  refine ⟨8 * C, by positivity, fun E Ω _ _ _ _ _ _ N hN hE l _ D hP e he => ?_⟩
  obtain ⟨r, hr, hk⟩ := hK E Ω N hN hE l D hP e he
  obtain ⟨g, hg, hg'⟩ := hG E Ω N hN hE l D e
  have h1 : minusLen D e ≤ ((r * g : ℕ) : ℕ∞) := by
    push_cast
    exact (hL _ _ (ShaMinus D e) _ r hk).trans (by gcongr)
  have h2 : minusLen D e ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top _) h1
  refine ⟨h2, ?_⟩
  have h3 : ((minusLen D e).toNat : ℝ) ≤ r * g := by exact_mod_cast ENat.toNat_le_of_le_coe h1
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_le
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hlN : (1 : ℝ) ≤ l * N := one_le_mul_of_one_le_of_one_le hl hN'
  have h4 : Real.log ((l : ℝ) * N) ≤ Real.log ((e : ℝ) * l * N) :=
    Real.log_le_log (by positivity) (by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) he')
  have h5 : 0 ≤ Real.log ((e : ℝ) * l * N) := (Real.log_nonneg hlN).trans h4
  have h6 : 0 ≤ Real.log l := Real.log_nonneg hl
  calc ((minusLen D e).toNat : ℝ) * Real.log l ≤ (r * g) * Real.log l := by gcongr
    _ = (r * Real.log l) * g := by ring
    _ ≤ (C * Module.finrank ℚ E * (e + 1) * Real.log ((e : ℝ) * l * N)) *
        (8 * l * Module.finrank ℚ E * Real.log ((e : ℝ) * l * N)) := by
      refine mul_le_mul hr (hg'.trans (by gcongr)) (by positivity) (by positivity)
    _ = _ := by ring
end UpperTheory.V.Odd
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd
open UpperTheory UpperTheory.V UpperTheory.V.Odd
namespace UpperTheory.V.Odd
theorem _root_.solution : ∃ C : ℝ, 0 ≤ C ∧ StickBound C := stick_of killPow lenPow gen
end UpperTheory.V.Odd
