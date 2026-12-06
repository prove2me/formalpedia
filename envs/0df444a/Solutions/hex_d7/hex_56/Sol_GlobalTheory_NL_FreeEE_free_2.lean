-- Prove2me | solution 2 for GlobalTheory.NL.FreeEE.free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:22:19.16149+00:00
-- url     : https://prove2.me/submissions/f81753bd-6e0a-49c4-b95e-5b886da46b60

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_69.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFree
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_63.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRingFreeOverFrobeniusImage
import Theorems.hex_22.hex_91.Thm_GlobalTheory_NL_FreeEE_comb_sub
import Theorems.hex_7e.hex_97.Thm_GlobalTheory_NL_FreeEE_torsionFree
import Theorems.hex_55.hex_5c.Thm_GlobalTheory_NL_FreeEE_step_surj
import Theorems.hex_88.hex_38.Thm_GlobalTheory_NL_FreeEE_surj
import Theorems.hex_8c.hex_6c.Thm_GlobalTheory_NL_FreeEE_step_inj
import Theorems.hex_df.hex_b5.Thm_GlobalTheory_NL_FreeEE_inj
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_9b.hex_c2.Thm_GlobalTheory_PrincipalCompletion_torsionFree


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
namespace GlobalTheory.NL.FreeEE
theorem _root_.solution (p : ℕ) [IsAdicComplete (Ideal.span {(p : E)}) E] (π : A) (φA : A →+* A)
    (hπ : IsUnit (ι π)) (hφ : ∀ a, φE (ι a) = ι (φA a)) (Q : A) (hQ : φA π = π * Q)
    (hd : ∀ (x : E) (k : ℕ), ∃ (a : A) (m : ℕ), x * ι (π ^ m) - ι a ∈ Ideal.span {(p : E) ^ k})
    (hs : ∀ (a : A) (k : ℕ), ι a ∈ Ideal.span {(p : E) ^ k} → ∃ b : A, a = (p : A) ^ k * b)
    (hA : ∀ a : A, (p : A) * a = 0 → a = 0)
    (hb : ∀ y : A, ∃! c : Fin N → A, y = ∑ j, e j * φA (c j)) :
    ∀ x : E, ∃! c : Fin N → E, x = ∑ j, ι (e j) * φE (c j) := by
  intro x
  obtain ⟨c, hc⟩ := surj ι φE e p
    (step_surj ι φE e p π hπ φA hφ Q hQ hd fun y => (hb y).exists) x
  refine ⟨c, hc, fun c' hc' => ?_⟩
  have h0 := inj ι φE e p (torsionFree ι p π hπ hd hs hA)
    (step_inj ι φE e p π hπ φA hφ hd hs hb) (c' - c)
    (by rw [comb_sub]; exact sub_eq_zero.2 (hc'.symm.trans hc))
  exact sub_eq_zero.1 h0
end GlobalTheory.NL.FreeEE
