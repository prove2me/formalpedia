-- Prove2me | solution 1 for GlobalTheory.ParHecke.Model.isTOp_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:13.458995+00:00
-- url     : https://prove2.me/submissions/043bf010-bcdf-494c-82cc-4279d6df1da0

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_b7.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCompactParahoric
import Theorems.hex_5f.hex_db.Thm_GlobalTheory_ParHecke_Model_isReps_central
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.Model
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A D D' : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
namespace GlobalTheory.ParHecke.Model
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (A ⊕ D) k) V)
    (ξ : kˣ →* ℂˣ) {g : GL (A ⊕ D) k} (hg : ∀ j, j * g = g * j) {x : V} (hx : x ∈ typeSpace π ξ) (y : V) :
    IsTOp π ξ g x y ↔ y = π g x := by
  constructor
  · intro h
    simpa using h _ _ (isReps_central hg)
  · rintro rfl R d ⟨h1, h2⟩
    obtain ⟨j₀, ⟨hj₀, -⟩, hu⟩ := h2 1 (one_mem _)
    have hR : R = {j₀} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hj₀, fun j hj => hu j ⟨hj, ?_⟩⟩
      rw [hg j]
      have := inv_mem (h1 j hj).1
      simpa using this
    subst hR
    rw [Finset.sum_singleton, hg j₀, map_mul, Module.End.mul_apply, hx j₀ (h1 j₀ hj₀).1 _ (h1 j₀ hj₀).2,
      map_smul, smul_smul]
    simp
end GlobalTheory.ParHecke.Model
