-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds.killsCoker_M_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:04:37.185837+00:00
-- url     : https://prove2.me/submissions/e98c1ac0-1200-4498-aa14-1c7bb56b84df

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds
open GlobalTheory.BK PowerSeries
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
omit [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
namespace GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds
theorem _root_.solution {P : PhiMod O K l e a ι} {Q : PhiMod O K l e a κ} (F : Hom P Q) (n : ℕ) :
    KillsCoker F.app n P.M Q.M ↔ ∀ q : F.coker, n • q = 0 := by
  constructor
  · intro h q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, hx, hxy⟩ := h y y.2
    rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, hx, hxy⟩
  · intro h y hy
    have h1 := h (Submodule.Quotient.mk ⟨y, hy⟩)
    rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    exact h1
end GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds
