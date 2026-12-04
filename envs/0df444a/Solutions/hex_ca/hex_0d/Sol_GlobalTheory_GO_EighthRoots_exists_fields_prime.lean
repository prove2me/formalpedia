-- Prove2me | solution 1 for GlobalTheory.GO.EighthRoots.exists_fields_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:00:31.317722+00:00
-- url     : https://prove2.me/submissions/d7be55c7-b6f7-421d-aabc-2db7f9d7a885

import Mathlib
import Definitions.hex_1e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfCore
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
import Theorems.hex_ba.hex_47.Thm_GlobalTheory_GO_EighthRoots_exists_fields_ok_eleven
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.EighthRoots
namespace GlobalTheory.GO.EighthRoots
theorem _root_.solution :
    ∃ (X : Fields) (p : ℕ), X.Core ∧ IsGalois ℚ X.E ∧ (∀ s t : X.E ≃ₐ[ℚ] X.E, s * t = t * s) ∧ p.Prime ∧ 5 ≤ p ∧
      Algebra.IsUnramifiedIn (𝓞 X.E) (Ideal.span {(p : ℤ)}) ∧ (Ideal.span {((p : ℕ) : 𝓞 X.Kq)}).IsPrime ∧
      ∀ Q : HeightOneSpectrum (𝓞 X.E), ((p : ℕ) : 𝓞 X.E) ∈ Q.asIdeal → Q ≠ conjPrime₂ Q := by
  obtain ⟨X, hX, -, hG, hab, hur, hin, hsp⟩ := exists_fields_ok_eleven
  exact ⟨X, 11, hX.core, hG, hab, by norm_num, by norm_num, hur, hin, hsp⟩
end GlobalTheory.GO.EighthRoots
