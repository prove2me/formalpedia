-- Prove2me | solution 1 for PositivityTheory.LocInh.galT_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:14:37.885664+00:00
-- url     : https://prove2.me/submissions/04802d8e-60d5-442e-8487-1ed8df253485

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Theorems.hex_0b.hex_20.Thm_PositivityTheory_LocInh_galT_coeff
import Theorems.hex_c3.hex_d9.Thm_PositivityTheory_LocInh_galT_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (g h : GQ l) (x : OCb l) : galT (g * h) x = galT g (galT h x) :=
  galT_ext fun n y hy => by
    obtain ⟨y₁, h₁, e₁⟩ := galT_coeff h x n y hy
    obtain ⟨y₂, h₂, e₂⟩ := galT_coeff g (galT h x) n y₁ e₁
    exact ⟨y₂, by rw [h₂, h₁, map_mul]; rfl, e₂⟩
end PositivityTheory.LocInh
