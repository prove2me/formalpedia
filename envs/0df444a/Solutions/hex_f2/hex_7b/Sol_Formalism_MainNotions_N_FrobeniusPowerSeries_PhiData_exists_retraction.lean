-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.exists_retraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:50:38.662876+00:00
-- url     : https://prove2.me/submissions/7ffef02a-5cea-458a-b52f-62fb80ad8346

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Theorems.hex_55.hex_5e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_ContD_isDist_phiX
import Theorems.hex_76.hex_a7.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_ContD_wdeg_phiX
import Theorems.hex_6d.hex_61.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_ContD_eq_of_X
import Theorems.hex_d8.hex_63.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_exists_weierstrass_substitution


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution :
    ∃ lam : O⟦X⟧ →ₗ[O] O⟦X⟧, (∀ a b : O⟦X⟧, lam (P.φ a * b) = a * lam b) ∧ (∀ a, lam (P.φ a) = a) := by
  have hD := P.ContD_wdeg_phiX
  obtain ⟨h, hX, -, hu⟩ := exists_weierstrass_substitution (P.φ X) (P.ContD_isDist_phiX hϖ) hD
  have hh : ∀ f, h f = P.φ f := P.ContD_eq_of_X hϖ h hX
  choose c hc using fun f => (hu f).exists
  have huniq : ∀ f d, f = ∑ i : Fin (wdeg (P.φ X)), X ^ (i : ℕ) * h (d i) → c f = d :=
    fun f d hd => (hu f).unique (hc f) hd
  let lam : O⟦X⟧ →ₗ[O] O⟦X⟧ :=
    { toFun := fun f => c f ⟨0, hD⟩
      map_add' := fun f g => by
        have := huniq (f + g) (fun i => c f i + c g i) (by
          simp only [map_add, mul_add, Finset.sum_add_distrib]
          rw [← hc f, ← hc g])
        exact congrFun this _
      map_smul' := fun r f => by
        have := huniq (r • f) (fun i => r • c f i) (by
          simp only [map_smul, mul_smul_comm]
          rw [← Finset.smul_sum, ← hc f])
        exact congrFun this _ }
  refine ⟨lam, ?_, ?_⟩
  · intro a b
    rw [← hh a]
    have := huniq (h a * b) (fun i => a * c b i) (by
      simp only [map_mul]
      conv_lhs => rw [hc b]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
    exact congrFun this _
  · intro a
    rw [← hh a]
    have := huniq (h a) (fun i => if (i : ℕ) = 0 then a else 0) (by
      rw [Finset.sum_eq_single ⟨0, hD⟩]
      · simp
      · intro b _ hb
        have : (b : ℕ) ≠ 0 := fun h0 => hb (Fin.ext h0)
        simp [this]
      · intro hn; exact absurd (Finset.mem_univ _) hn)
    have h2 := congrFun this ⟨0, hD⟩
    have h3 : c (h a) ⟨0, hD⟩ = a := by simpa using h2
    exact h3
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
