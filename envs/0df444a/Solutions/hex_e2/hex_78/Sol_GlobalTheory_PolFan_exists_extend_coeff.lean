-- Prove2me | solution 1 for GlobalTheory.PolFan.exists_extend_coeff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:25:16.087045+00:00
-- url     : https://prove2.me/submissions/645c32f3-be54-4ffb-a003-f80ff3d6ca82

import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_45.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionBarycentreCellNextStage
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan
theorem _root_.solution {R : Type*} [Semiring R] {p n : ℕ} (e : Fin p ↪ Fin n) (d : Fin p → R) :
    ∃ r : Fin n → R, (∀ j, r (e j) = d j) ∧ (∀ x, x ∉ Set.range e → r x = 0) ∧
      ∀ {M : Type _} [AddCommMonoid M] [Module R M] (f : Fin n → M), ∑ x, r x • f x = ∑ j, d j • f (e j) := by
  classical
  refine ⟨fun x => if h : ∃ j, e j = x then d h.choose else 0, ?_, ?_, ?_⟩
  · intro j
    have h : ∃ j', e j' = e j := ⟨j, rfl⟩
    simp only [dif_pos h]
    rw [e.injective h.choose_spec]
  · intro x hx
    have h : ¬∃ j, e j = x := by simpa [Set.mem_range] using hx
    simp only [dif_neg h]
  · intro M _ _ f
    symm
    refine Fintype.sum_of_injective e e.injective _ _ (fun x hx => ?_) (fun j => ?_)
    · have h : ¬∃ j, e j = x := by simpa [Set.mem_range] using hx
      simp only [dif_neg h, zero_smul]
    · have h : ∃ j', e j' = e j := ⟨j, rfl⟩
      simp only [dif_pos h]
      rw [e.injective h.choose_spec]
