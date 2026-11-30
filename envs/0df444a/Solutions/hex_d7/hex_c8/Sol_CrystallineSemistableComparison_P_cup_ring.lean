-- Prove2me | solution 1 for CrystallineSemistableComparison.P.cup_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:46:00.830129+00:00
-- url     : https://prove2.me/submissions/cd1cc694-8882-4bab-8b0c-80cccd2b602c

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_f8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexPairingSign
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Theorems.hex_4c.hex_61.Thm_CrystallineSemistableComparison_P_cup_cls
import Theorems.hex_05.hex_79.Thm_CrystallineSemistableComparison_Auxff_cls_congr
import Theorems.hex_89.hex_25.Thm_CrystallineSemistableComparison_Auxff_unit_left
import Theorems.hex_b2.hex_6b.Thm_CrystallineSemistableComparison_Auxff_unit_right
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj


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
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (A : C ⥤ CommAlgCat.{w} R), (∀ n (x : H (modF A) n), (mulP A).cup (Nat.zero_add n) (oneH A) x = x ∧ (mulP A).cup (Nat.add_zero n) x (oneH A) = x) ∧ ∀ {p q r a b n : ℕ} (h₁ : p + q = a) (h₂ : a + r = n) (h₃ : q + r = b) (h₄ : p + b = n) x y z, (mulP A).cup h₂ ((mulP A).cup h₁ x y) z = (mulP A).cup h₄ x ((mulP A).cup h₃ y z) := by
  intro R _ C _ A
  refine ⟨fun n x => ?_, fun {p q r a b n} h₁ h₂ h₃ h₄ x y z => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj (cx (modF A)) n).1 x
    constructor
    · obtain ⟨hc, e⟩ := CrystallineSemistableComparison.P.cup_cls (mulP A) (Nat.zero_add n) (fun s => (1 : A.obj (s.obj (Fin.last 0)))) f
        (oneH._proof_1 A) hf
      exact e.trans (CrystallineSemistableComparison.Auxff.cls_congr _ (CrystallineSemistableComparison.Auxff.unit_left A f) _ _)
    · obtain ⟨hc, e⟩ := CrystallineSemistableComparison.P.cup_cls (mulP A) (Nat.add_zero n) f (fun s => (1 : A.obj (s.obj (Fin.last 0))))
        hf (oneH._proof_1 A)
      exact e.trans (CrystallineSemistableComparison.Auxff.cls_congr _ (CrystallineSemistableComparison.Auxff.unit_right A f) _ _)
  · obtain ⟨f, hf, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj (cx (modF A)) p).1 x
    obtain ⟨g, hg, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj (cx (modF A)) q).1 y
    obtain ⟨k, hk, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj (cx (modF A)) r).1 z
    obtain ⟨c1, e1⟩ := CrystallineSemistableComparison.P.cup_cls (mulP A) h₁ f g hf hg
    obtain ⟨c3, e3⟩ := CrystallineSemistableComparison.P.cup_cls (mulP A) h₃ g k hg hk
    rw [e1, e3]
    obtain ⟨c2, e2⟩ := CrystallineSemistableComparison.P.cup_cls (mulP A) h₂ _ k c1 hk
    obtain ⟨c4, e4⟩ := CrystallineSemistableComparison.P.cup_cls (mulP A) h₄ f _ hf c3
    rw [e2, e4]
    exact CrystallineSemistableComparison.Auxff.cls_congr _ (CrystallineSemistableComparison.Auxff.assoc A h₁ h₂ h₃ h₄ f g k) _ _
end CrystallineSemistableComparison.P
