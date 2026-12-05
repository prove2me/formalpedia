-- Prove2me | solution 1 for GlobalTheory.NL.FreeEE.inj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:12:58.890608+00:00
-- url     : https://prove2.me/submissions/af0d4393-2ed9-49d8-bf85-0980e8baf985

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_69.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFree
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_63.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRingFreeOverFrobeniusImage
import Theorems.hex_d6.hex_44.Thm_GlobalTheory_NL_FreeEE_comb_add_mul
import Theorems.hex_2c.hex_55.Thm_GlobalTheory_NL_FreeEE_comb_zero
import Theorems.hex_69.hex_bf.Thm_GlobalTheory_NL_FreeEE_eq_zero_of_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FreeEE
variable {A E : Type} [CommRing A] [CommRing E] (ι : A →+* E) (φE : E →+* E) {N : ℕ} (e : Fin N → A)
theorem solution (p : ℕ) [IsHausdorff (Ideal.span {(p : E)}) E]
    (tf : ∀ x : E, (p : E) * x = 0 → x = 0)
    (sinj : ∀ c : Fin N → E, (p : E) ∣ comb ι φE e c → ∀ j, (p : E) ∣ c j) :
    ∀ c, comb ι φE e c = 0 → c = 0 := by
  have key : ∀ (k : ℕ) (c : Fin N → E), comb ι φE e c = 0 → ∀ j, (p : E) ^ k ∣ c j := by
    intro k
    induction k with
    | zero => intro c _ j; simp
    | succ k ih =>
      intro c hc
      choose c' hc' using sinj c (hc ▸ dvd_zero _)
      have h1 : c = fun j => (0 : Fin N → E) j + (p : E) * c' j :=
        funext fun j => by rw [hc' j, Pi.zero_apply, zero_add]
      have h2 : comb ι φE e c' = 0 := by
        apply tf
        rw [h1, comb_add_mul ι φE e _ _ _ (by simp), comb_zero, zero_add] at hc
        exact hc
      intro j
      rw [hc' j, pow_succ']
      exact mul_dvd_mul_left _ (ih c' h2 j)
  intro c hc
  funext j
  exact eq_zero_of_dvd p _ fun k => key k c hc j
