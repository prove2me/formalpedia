-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:00:54.41215+00:00
-- url     : https://prove2.me/submissions/3ad58ac4-2eb3-49f4-a164-fdf9c7b2340a

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
import Theorems.hex_d3.hex_43.Thm_GlobalTheory_CompanionTheory_OneSurjC_Vn_sub
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_sub
import Theorems.hex_bb.hex_8d.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_zero
import Theorems.hex_4b.hex_60.Thm_GlobalTheory_CompanionTheory_OneSurjC_Vn_zero
import Theorems.hex_d5.hex_ce.Thm_GlobalTheory_CompanionTheory_OneSurjC_kill
import Theorems.hex_b5.hex_e4.Thm_GlobalTheory_CompanionTheory_OneSurjC_cut
import Theorems.hex_76.hex_9c.Thm_GlobalTheory_CompanionTheory_OneSurjC_dv_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R}
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution {n t : ℕ} {x : ∀ p q, K.X p q} (hx : x ∈ K.T n) (hD : K.D x = 0) (hs : Vn K (t + 1) x)
    (hex : ∀ p (y : K.X p t), K.dv p t y = 0 → y ∈ (K.col p).B t) :
    ∃ w, Pv K n w ∧ Vn K t w ∧ Vn K t (x - K.D w) := by
  by_cases h : t ≤ n
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + t := ⟨n - t, by omega⟩
    obtain ⟨g, h1, h2, h3⟩ := kill p t (x p t) (hex p _ (dv_top hD hs p))
    refine ⟨g, h1, h2, ?_⟩
    have e : x - K.D g = (x - K.sgl p t (x p t)) - (K.D g - K.sgl p t (x p t)) := by abel
    rw [e]
    exact (cut rfl hx hs).sub h3
  · refine ⟨0, Pv.zero _, Vn.zero _, ?_⟩
    rw [map_zero, sub_zero]
    exact fun p q hq => hx p q (by omega)
end GlobalTheory.CompanionTheory.OneSurjC
