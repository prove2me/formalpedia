-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__sum_orbits_inv_card_stabilizer_5dfa7b94809b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:37:34.630557+00:00
-- url     : https://prove2.me/submissions/b6af8809-4be3-452a-bba1-d3a845bddbfa

import Definitions.hex_5f.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ForPrimeFlagLattice
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_f4.hex_a3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfFibreStructure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MulAction
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (A G : Type) [Group A] [MulAction A G] [Finite A] [Finite G] :
    ∑ᶠ ω : Quotient (orbitRel A G), ((Nat.card (stabilizer A ω.out) : ℕ) : ℝ)⁻¹ =
      (Nat.card G : ℝ) / (Nat.card A : ℝ) := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (Quotient (orbitRel A G))
  rw [finsum_eq_sum_of_fintype]
  have hA : (0 : ℝ) < (Nat.card A : ℝ) := by exact_mod_cast Nat.card_pos
  have h1 : ∀ ω : Quotient (orbitRel A G),
      ((Nat.card (stabilizer A ω.out) : ℕ) : ℝ)⁻¹ = (Nat.card (orbit A ω.out) : ℝ) / (Nat.card A : ℝ) := by
    intro ω
    have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group A ω.out
    have h' : (Nat.card (orbit A ω.out) : ℝ) * (Nat.card (stabilizer A ω.out) : ℝ) = (Nat.card A : ℝ) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact_mod_cast h
    have hs : (0 : ℝ) < (Nat.card (stabilizer A ω.out) : ℝ) := by exact_mod_cast Nat.card_pos
    haveI : Nonempty (orbit A ω.out) := ⟨⟨_, mem_orbit_self _⟩⟩
    have ho : (0 : ℝ) < (Nat.card (orbit A ω.out) : ℝ) := by exact_mod_cast Nat.card_pos
    rw [← h']
    field_simp
  rw [Finset.sum_congr rfl fun ω _ => h1 ω, ← Finset.sum_div]
  congr 1
  have h2 : Nat.card G = ∑ ω : Quotient (orbitRel A G), Nat.card (orbit A ω.out) := by
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits A G), Nat.card_sigma]
  rw [h2]
  push_cast
  rfl
end Formalism.MainNotions.BridgeLemma₂
