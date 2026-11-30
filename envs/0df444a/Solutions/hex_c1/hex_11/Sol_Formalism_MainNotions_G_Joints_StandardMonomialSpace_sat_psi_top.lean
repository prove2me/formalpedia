-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.sat_psi_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:36:16.524178+00:00
-- url     : https://prove2.me/submissions/0651fe1b-e531-4191-a342-5f077a27a3c5

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (O : Type) [CommRing O]
    (N n : ℕ) (LL : Letters (Fin N))
    (hA2 : ∀ B : Fin N → ℕ,
      Submodule.span O {G | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n), IsSt P.mu I ∧ G = Psi O P.mu I} =
        Pol O n B) :
    Submodule.span O {G : MvPolynomial (Fin N × Fin n) O | ∃ (B : Fin N → ℕ) (P : PPath n N LL B)
      (I : ℤ → Finset (Fin n)), IsSt P.mu I ∧ G = Psi O P.mu I} = ⊤ := by
  rw [eq_top_iff]
  intro f _
  induction f using MvPolynomial.induction_on' with
  | monomial u a =>
    have h1 : monomial u a ∈ Pol O n (fun i => multideg u i) := by
      unfold Pol
      rw [mem_restrictSupport_iff]
      intro d hd
      have := support_monomial_subset hd
      rw [Finset.mem_singleton] at this
      subst this
      intro i
      rfl
    rw [← hA2] at h1
    refine Submodule.span_mono ?_ h1
    rintro G ⟨P, I, hI, rfl⟩
    exact ⟨_, P, I, hI, rfl⟩
  | add p q hp hq => exact Submodule.add_mem _ (hp trivial) (hq trivial)
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
