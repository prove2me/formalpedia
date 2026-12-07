-- Prove2me | solution 1 for UpperTheory.V.ML.ineTau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:30.411511+00:00
-- url     : https://prove2.me/submissions/a5b44a81-3598-4418-a00d-2b238403075a

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_a3.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_PlacesQ
import Definitions.hex_b5.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_CycIne
import Definitions.hex_77.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IneTau
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_2a.hex_f2.Thm_UpperTheory_V_B1_cycIne
import Theorems.hex_3a.hex_0f.Thm_UpperTheory_V_B1_cycN_eq_iff
import Theorems.hex_a7.hex_0f.Thm_UpperTheory_V_B3_GenLe_map
import Theorems.hex_38.hex_5e.Thm_UpperTheory_V_B3_placesQ
import Theorems.hex_19.hex_5a.Thm_UpperTheory_V_LDataCardLeFinrank_ineFixRoots
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise
namespace UpperTheory.V.ML
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (q : ℕ), q.Prime → (∀ A : ValuationSubring Ω, Over A q → ∀ b : (ZMod q)ˣ, ∃ t ∈ Ine (F := ℚ) A, Lifts q b t) ∧ ∃ τ : G ℚ Ω, IsTau q τ := by
  intro Ω _ _ _ q hq
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hall : ∀ x : (ZMod q)ˣ, x ∈ B3.pPart q q := by
    intro x
    unfold B3.pPart
    rw [MonoidHom.mem_ker]
    have h : q / q ^ q.factorization q = 1 := by
      rw [hq.factorization_self, pow_one, Nat.div_self hq.pos]
    have hs : Subsingleton (ZMod (q / q ^ q.factorization q))ˣ := by
      rw [h]
      infer_instance
    exact Subsingleton.elim _ _
  have part1 : ∀ A : ValuationSubring Ω, Over A q → ∀ b : (ZMod q)ˣ,
      ∃ t ∈ Ine (F := ℚ) A, Lifts q b t := by
    intro A hA b
    have hA' : A.valuation (q : Ω) < 1 := by
      unfold Over at hA
      exact hA
    have hmap := B1.cycIne Ω q q A hA'
    have hb : b ∈ Subgroup.map (B1.cycN ℚ Ω q) (Ine A) := by
      rw [hmap]
      exact hall b
    obtain ⟨t, ht, htb⟩ := hb
    refine ⟨t, ht, ?_⟩
    unfold Lifts Pows
    exact (B1.cycN_eq_iff ℚ Ω q t b).1 htb
  refine ⟨part1, ?_⟩
  obtain ⟨A, hA⟩ := (B3.placesQ Ω).1 q hq
  obtain ⟨b, hgen⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hA2 : Over A q := by
    unfold Over
    exact hA
  obtain ⟨t, ht, hl⟩ := part1 A hA2 b
  refine ⟨t, ?_⟩
  unfold IsTau
  refine ⟨?_, ?_⟩
  · intro k hk
    unfold fixMu
    intro ζ hζ
    exact ((LDataCardLeFinrank.ineFixRoots ℚ Ω q A hA k hk ζ hζ).2 t ht)
  · unfold GenAt
    exact ⟨b, hgen, hl⟩
end UpperTheory.V.ML
