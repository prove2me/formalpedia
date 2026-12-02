-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EdgeProduct.etCup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:27:21.71517+00:00
-- url     : https://prove2.me/submissions/3e9aeb41-e326-4b98-9c13-94a99de5da78

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_7b.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecPairApply
import Theorems.hex_3e.hex_8b.Thm_GlobalTheory_CompanionTheory_EdgeProduct_cupC_glob
import Theorems.hex_8d.hex_97.Thm_GlobalTheory_CompanionTheory_EdgeProduct_cast_cup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeProduct
variable {q : ℕ} {C : Type 1} [Category.{0} C]
namespace GlobalTheory.CompanionTheory.EdgeProduct
theorem _root_.solution : CrystallineSemistableComparison.E.EtSpec → CrystallineSemistableComparison.E.ResGood → CrystallineSemistableComparison.E.EdgeCup → CrystallineSemistableComparison.E.RepBasic → CrystallineSemistableComparison.E.RepCup →
    CrystallineSemistableComparison.E.KapMul → CrystallineSemistableComparison.E.EtCup := by
  intro hSpec hGood hEdge hBasic hRC hK hG hT q _ C _ P X Y i i' i'' hi j j' j'' hj x y
  subst hi
  have h : (j : ℤ) + (j' : ℤ) = (j'' : ℤ) := by omega
  rw [cast_cup h]
  obtain ⟨a, ha⟩ := (hBasic (ZMod q) (GlobalTheory.EtC.res (ZMod q) (tw q i)) X (j : ℤ)).1 x
  obtain ⟨b, hb⟩ := (hBasic (ZMod q) (GlobalTheory.EtC.res (ZMod q) (tw q i')) X (j' : ℤ)).1 y
  have hab := hRC (ZMod q) _ _ _ (twPair q i i') X _ _ _ h x y a b ha hb
  have ea := (hSpec hG q C P X Y i j x).1 a ha
  have eb := (hSpec hG q C P X Y i' j' y).1 b hb
  have e := hEdge ℤ C P.L P.L P.L (P.res i) (P.res i') (P.res (i + i')) (mulP (lcF P.S q))
    (resPair hK hT P i i') (hGood hG q C P i) (hGood hG q C P i') j j' j'' hj
    (Y.glob i j a) (Y.glob i' j' b) (Y.et i j x) (Y.et i' j' y) ea eb
  have e' := (congrArg (fun z => (P.res (i + i')).Edge z
    ((mulP (lcF P.S q)).cup hj (Y.et i j x) (Y.et i' j' y))) (cupC_glob P Y i i' j j' j'' hj a b)).mp e
  exact ((hSpec hG q C P X Y (i + i') j'' _).2 _ ⟨_, hab, e'⟩).symm
end GlobalTheory.CompanionTheory.EdgeProduct
