-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.cocycle_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:52:38.394533+00:00
-- url     : https://prove2.me/submissions/428d6173-50f2-41da-b4f7-fd078218c606

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_45.hex_d8.Thm_GlobalTheory_CompanionTheory_NatCoh_E_surj
import Theorems.hex_52.hex_0d.Thm_GlobalTheory_CompanionTheory_NatCoh_dp_zero
import Theorems.hex_00.hex_25.Thm_GlobalTheory_CompanionTheory_NatCoh_rel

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
variable {R : Type} [CommRing R] (N : Mn ⥤ ModuleCat.{w} R)
namespace GlobalTheory.CompanionTheory.NatCoh
theorem _root_.solution {p : ℕ} (e : Ch (p + 2) → Vv N) (he : d N (p + 2) (e : Cn N (p + 2)) = 0)
    (h0 : ∀ k, e (E 0 k) = 0) (h1 : ∀ k, e (E 1 k) = 0) (s : Ch (p + 2)) : e s = 0 := by
  have key : ∀ (b : ℕ) (k : Ch (p + 1)), e (E b k) = 0 := by
    intro b k
    induction b with
    | zero => exact h0 k
    | succ b ih =>
      have h := rel N e he b 1 k
      have hz : (fun x => e (E 1 x)) = fun _ => 0 := funext h1
      rw [hz, dp_zero, ih, map_zero, smul_zero, add_zero, zero_add] at h
      have h2 := congrArg (fun v => (-1 : ℤ) ^ (p + 2) • v) h
      simpa [smul_smul, ← mul_pow, ← pow_add] using h2
  rw [← E_surj s]
  exact key _ _
end GlobalTheory.CompanionTheory.NatCoh
