-- Prove2me | solution 1 for GlobalTheory.TorusExt.isNsmul_iff_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:06:34.056893+00:00
-- url     : https://prove2.me/submissions/b30040ba-6b4a-42ad-9462-02e19dec0f36

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Theorems.hex_59.hex_c5.Thm_GlobalTheory_TorusExt_isZero_iff_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
namespace GlobalTheory.TorusExt
theorem _root_.solution (k : ℕ) (g h : GtPtF D F) : GtPtF.IsNsmul k g h ↔ h = k • g := by
  constructor
  · rintro ⟨gs, h₀, hs, rfl⟩
    have key : ∀ i (hi : i < k + 1), gs ⟨i, hi⟩ = i • g := by
      intro i
      induction i with
      | zero => exact fun _ => ((isZero_iff_eq _).1 h₀).trans (zero_nsmul g).symm
      | succ i ih =>
        exact fun hi => ((isAdd_iff_eq _ _ _).1 (hs ⟨i, by omega⟩)).trans
          ((congrArg (· + g) (ih (by omega))).trans (succ_nsmul g i).symm)
    exact key k (Nat.lt_succ_self k)
  · rintro rfl
    exact ⟨fun i => i.val • g, (isZero_iff_eq _).2 (zero_nsmul g),
      fun i => (isAdd_iff_eq _ _ _).2 (succ_nsmul g i), rfl⟩
end GlobalTheory.TorusExt
