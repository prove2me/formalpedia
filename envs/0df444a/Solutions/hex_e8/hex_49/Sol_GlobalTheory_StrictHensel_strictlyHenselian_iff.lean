-- Prove2me | solution 1 for GlobalTheory.StrictHensel.strictlyHenselian_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:20:31.978657+00:00
-- url     : https://prove2.me/submissions/f0ff27fa-6804-43d0-b192-763387a0a4ec

import Mathlib
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselianStatement
import Definitions.hex_27.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianIff
import Theorems.hex_79.hex_28.Thm_GlobalTheory_StrictHensel_henselian_of_sections
import Theorems.hex_74.hex_46.Thm_GlobalTheory_StrictHensel_isSepClosed_of_sections
import Theorems.hex_23.hex_60.Thm_GlobalTheory_StrictHensel_sections_of_henselian_sepClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.StrictHensel
namespace GlobalTheory.StrictHensel
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R],
    (∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] (q : Ideal A) [q.IsPrime],
      q.comap (algebraMap R A) = maximalIdeal R →
        ∃ s : A →ₐ[R] R, (maximalIdeal R).comap s.toRingHom = q) ↔
      (HenselianLocalRing R ∧ IsSepClosed (ResidueField R)) := by
  intro R _ _
  refine ⟨fun H => ⟨henselian_of_sections H, isSepClosed_of_sections H⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  intro A _ _ _ q _ hq
  exact sections_of_henselian_sepClosed A q hq
end GlobalTheory.StrictHensel
