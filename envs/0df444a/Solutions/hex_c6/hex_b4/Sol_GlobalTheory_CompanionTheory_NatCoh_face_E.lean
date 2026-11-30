-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.face_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:27:30.280183+00:00
-- url     : https://prove2.me/submissions/790d2f36-0f47-4abf-a921-12f2c6a3424e

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_a2.hex_d8.Thm_GlobalTheory_CompanionTheory_NatCoh_ch_congr
import Theorems.hex_78.hex_5c.Thm_GlobalTheory_CompanionTheory_NatCoh_exists_ch
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_CompanionTheory_NatCoh_face_ch
import Theorems.hex_fa.hex_15.Thm_GlobalTheory_CompanionTheory_NatCoh_E_ch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh
namespace GlobalTheory.CompanionTheory.NatCoh
theorem _root_.solution {p : ℕ} (i : Fin (p + 1)) (b : ℕ) (y : Ch (p + 1)) :
    face i.castSucc.castSucc (E b y) = E b (face i.castSucc y) := by
  obtain ⟨c, hc, rfl⟩ := exists_ch y
  rw [E_ch, face_ch, face_ch, E_ch]
  refine ch_congr _ _ (funext fun x => ?_)
  have hl : ∀ {m : ℕ} (a : Fin (m + 1)), a.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := fun a => by
    have := a.2
    ext; simp [Fin.succAbove, Fin.lt_def]
    rw [if_neg (by omega)]; simp
  induction x using Fin.lastCases with
  | last => simp [hl]
  | cast x =>
    have : i.castSucc.castSucc.succAbove x.castSucc = (i.castSucc.succAbove x).castSucc := by
      ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp
    simp [this, hl]
end GlobalTheory.CompanionTheory.NatCoh
