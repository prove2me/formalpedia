-- Prove2me | solution 1 for P2M_PositivityTheory_HtPt_Re_tn_stab__74cb8200f66e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:33:12.291549+00:00
-- url     : https://prove2.me/submissions/2779b10a-e812-4bad-9f96-430861ac063f

import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_d1.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReProd
import Theorems.hex_7a.hex_5e.Thm_PositivityTheory_HtPt_Re_tn_inr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix Kronecker
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {N₁ : Type} [AddCommGroup N₁] [Fintype N₁] [DecidableEq N₁]
  {N₂ : Type} [AddCommGroup N₂] [Fintype N₂] [DecidableEq N₂]
namespace PositivityTheory.HtPt.Re
theorem _root_.solution (A₁ : HopfOrder (C := C) R N₁) (A₂ : HopfOrder (C := C) R N₂) :
    ∀ g ∈ tn A₁.carrier A₂.carrier,
      (fun z : N₁ × N₂ => g (0, z.2)) ∈ tn A₁.carrier A₂.carrier := by
  intro g hg
  have h := Submodule.mem_map_of_mem
    (f := LinearMap.funLeft R C (AddMonoidHom.inr N₁ N₂ : N₂ → N₁ × N₂)) hg
  rw [tn_inr] at h
  convert mem_tn A₁.one_mem h using 1
  funext z
  simp
end PositivityTheory.HtPt.Re
