-- Prove2me | solution 1 for GlobalTheory.Tow.IsLevN.insert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:16:40.203409+00:00
-- url     : https://prove2.me/submissions/dd999fb1-b882-46ec-bb40-f714e491c516

import Mathlib
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CompIntField
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsLevDatHalfLatInd
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.NX
open scoped TensorProduct
open Classical
open GlobalTheory GlobalTheory.Tow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Tow
namespace IsLevN
theorem _root_.solution {E : ExpSet D} {N p : ℕ} (hN : IsLevN E N) (hp : p.Prime)
    (h : p ≠ 2 ∧ Nat.Coprime p E.l ∧ (∀ a, p ≠ E.pde a) ∧ (∀ a, p ≠ E.gp a) ∧ D.host.cls p = .splitK ∧
      ¬ p ∣ Ideal.absNorm D.host.ccK) : ∃ N', IsLevN E N' ∧ N ∣ N' ∧ p ∣ N' := by
  by_cases hd : p ∣ N
  · exact ⟨N, hN, dvd_rfl, hd⟩
  · refine ⟨p * N, ⟨mul_ne_zero hp.ne_zero hN.1, fun q hq hq' => ?_, ?_⟩, dvd_mul_left _ _, dvd_mul_right _ _⟩
    · rcases (Nat.Prime.dvd_mul hq).1 hq' with h1 | h1
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 h1]
        exact h
      · exact hN.2.1 q hq h1
    · exact (Nat.squarefree_mul ((Nat.Prime.coprime_iff_not_dvd hp).2 hd)).2 ⟨hp.prime.squarefree, hN.2.2⟩
end IsLevN
end GlobalTheory.Tow
