-- Prove2me | solution 1 for GlobalTheory.GrCl.gpm_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:36:25.294569+00:00
-- url     : https://prove2.me/submissions/07626278-4dcb-4a80-8858-29a4e6a63622

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_93.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannCellSpanPreserved
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GrCl
variable {S : Type} [CommRing S] {m a k b : ℕ}
variable {Q : Type} [AddCommGroup Q] [Module S Q]
namespace GlobalTheory.GrCl
theorem _root_.solution (w : GPm m a b) {e : ℕ} (he : e ≤ a ∨ b ≤ e) (i : Fin m) :
    (w.1 i : ℕ) < e ↔ (i : ℕ) < e := by
  by_cases hi : (i : ℕ) < a ∨ b ≤ (i : ℕ)
  · rw [w.2 i hi]
  · have hwi : ¬ ((w.1 i : ℕ) < a ∨ b ≤ (w.1 i : ℕ)) := fun h => by
      have := w.1.injective (w.2 _ h)
      rw [this] at h
      exact hi h
    omega
end GlobalTheory.GrCl
