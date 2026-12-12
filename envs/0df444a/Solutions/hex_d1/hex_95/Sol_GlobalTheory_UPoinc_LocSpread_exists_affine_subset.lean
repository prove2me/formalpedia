-- Prove2me | solution 1 for GlobalTheory.UPoinc.LocSpread.exists_affine_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:43:24.665881+00:00
-- url     : https://prove2.me/submissions/ab599709-b353-4924-92a1-a92594d4a08e

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_a8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitIntCastStalkIff
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.LocSpread
set_option backward.isDefEq.respectTransparency false
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {w : M.Z}
namespace GlobalTheory.UPoinc.LocSpread
theorem _root_.solution {V : M.Z.Opens} (hwV : w ∈ V) {s : Set Ω} (hs : s.Finite) (h : s ⊆ M.O w) :
    ∃ U : M.Z.Opens, U ≤ V ∧ IsAffineOpen U ∧ w ∈ U ∧ s ⊆ M.ringOn U := by
  have ho : IsOpen (⋂ x ∈ s, {z | x ∈ M.O z}) := hs.isOpen_biInter fun x _ => M.isOpen_setOf_mem_O x
  obtain ⟨U, hU, hw, hle⟩ := exists_isAffineOpen_mem_and_subset (U := V ⊓ ⟨_, ho⟩) (x := w)
    ⟨hwV, Set.mem_iInter₂.2 fun x hx => h hx⟩
  exact ⟨U, fun z hz => (hle hz).1, hU, hw, fun x hx => RatModel.mem_ringOn.2 fun z hz =>
    Set.mem_iInter₂.1 (hle hz).2 x hx⟩
end GlobalTheory.UPoinc.LocSpread
