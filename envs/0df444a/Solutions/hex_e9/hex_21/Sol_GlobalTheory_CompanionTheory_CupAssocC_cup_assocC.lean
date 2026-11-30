-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CupAssocC.cup_assocC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:18:34.313829+00:00
-- url     : https://prove2.me/submissions/4dd30ea8-44be-4b45-8e03-5174f8217ce0

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Theorems.hex_af.hex_1d.Thm_GlobalTheory_CompanionTheory_CupAssocC_term_id
import Theorems.hex_97.hex_37.Thm_GlobalTheory_CompanionTheory_CupAssocC_term_cupC
import Theorems.hex_9b.hex_95.Thm_GlobalTheory_CompanionTheory_CupAssocC_cupC_at
import Theorems.hex_57.hex_93.Thm_GlobalTheory_CompanionTheory_CupAssocC_term_one
import Theorems.hex_8b.hex_8a.Thm_GlobalTheory_CatH_DSq_term_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CupAssocC
namespace GlobalTheory.CompanionTheory.CupAssocC
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (A : C ⥤ CommAlgCat.{w} R), (∀ n (x : Cn (modF A) n), (mulP A).cupC (Nat.zero_add n) (fun s => (1 : A.obj (s.obj (Fin.last 0)))) x = x ∧ (mulP A).cupC (Nat.add_zero n) x (fun s => (1 : A.obj (s.obj (Fin.last 0)))) = x) ∧ ∀ {p q r a b n : ℕ} (h₁ : p + q = a) (h₂ : a + r = n) (h₃ : q + r = b) (h₄ : p + b = n) x y z, (mulP A).cupC h₂ ((mulP A).cupC h₁ x y) z = (mulP A).cupC h₄ x ((mulP A).cupC h₃ y z) := by
  intro R _ C _ A
  refine ⟨fun n x => ⟨?_, ?_⟩, ?_⟩
  · funext s
    rw [cupC_at, term_one, term_congr (modF A) s x (back_mono _) monotone_id
      (funext fun i => Fin.ext (by simp [back])), term_id]
    exact one_mul (M := A.obj (s.obj (Fin.last n))) _
  · funext s
    rw [cupC_at, term_one, term_congr (modF A) s x (front_mono _) monotone_id
      (funext fun i => Fin.ext (by simp [front])), term_id]
    exact mul_one (M := A.obj (s.obj (Fin.last n))) _
  · intro p q r a b n h₁ h₂ h₃ h₄ x y z
    funext s
    rw [cupC_at, cupC_at, term_cupC, term_cupC,
      term_congr (modF A) s x ((front_mono h₂).comp (front_mono h₁)) (front_mono h₄)
        (funext fun i => Fin.ext (by simp [front])),
      term_congr (modF A) s y ((front_mono h₂).comp (back_mono h₁)) ((back_mono h₄).comp (front_mono h₃))
        (funext fun i => Fin.ext (by simp [front, back])),
      term_congr (modF A) s z (back_mono h₂) ((back_mono h₄).comp (back_mono h₃))
        (funext fun i => Fin.ext (by simp [back]; omega))]
    exact mul_assoc (G := A.obj (s.obj (Fin.last n))) _ _ _
end GlobalTheory.CompanionTheory.CupAssocC
