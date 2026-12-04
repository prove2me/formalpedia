-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PolySes.dX_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:33:47.365038+00:00
-- url     : https://prove2.me/submissions/dc260363-17be-447d-af56-ff3145ec90e6

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Theorems.hex_de.hex_2b.Thm_GlobalTheory_CompanionTheory_PolySes_sh_single_zero
import Theorems.hex_4d.hex_8b.Thm_GlobalTheory_CompanionTheory_PolySes_sqMap_val
import Theorems.hex_58.hex_0e.Thm_GlobalTheory_CompanionTheory_PolySes_dX_eq
import Theorems.hex_77.hex_00.Thm_GlobalTheory_CompanionTheory_PolySes_ev_single_zero
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable (Q : Poly Φ) {a b : ℤ → IdF Φ.A} {r : ℤ}
namespace GlobalTheory.CompanionTheory.PolySes
theorem _root_.solution (h₁ : Q.Crit a r) (h₂ : Q.Crit a (r - 1)) (h₃ : Q.Crit b r) (h₄ : Q.Crit b (r - 1)) (T : C) :
    Function.Exact (sqMap (a r) (b r) (Q.j T)) (dX Q h₁ h₂ h₃ h₄ T) := by
  intro y
  constructor
  · intro hy
    obtain ⟨c, hm, hc⟩ := exists_rep Q _ _ y
    have hy0 : ev Q T (sh c) ∈ (b (r - 1)).S (Q.P T) := by
      have e := dX_eq Q h₁ h₂ h₃ h₄ y ⟨_, Ideal.mem_map_of_mem _ (ev_sh_mem Q h₁ h₂ hm)⟩ c hc rfl
      rw [hy] at e
      exact Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val e).symm
    have h0 : c 0 ∈ (a r).S T := by simpa using (h₁ T c).1 hm 0
    have hd : ev Q T (c - Finsupp.single 0 (c 0)) ∈ (b r).S (Q.P T) := by
      refine (h₃ T _).2 fun k => ?_
      cases k with
      | zero => simp
      | succ k =>
        have e : r - ((k + 1 : ℕ) : ℤ) = r - 1 - (k : ℤ) := by push_cast; ring
        rw [e]
        simpa [Finsupp.single_apply] using (h₄ T (sh c)).1 hy0 k
    refine ⟨⟨_, Ideal.mem_map_of_mem _ h0⟩, Subtype.ext ?_⟩
    rw [sqMap_val (a r) (b r) (Q.j T) _ (c 0) rfl, hc, ← ev_single_zero]
    refine (Ideal.Quotient.eq.2 ?_)
    rw [← map_sub]
    have := Ideal.neg_mem_iff _ |>.2 hd
    rwa [← map_neg, neg_sub] at this
  · rintro ⟨⟨x, hxm⟩, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hxm
    refine dX_eq Q h₁ h₂ h₃ h₄ _ 0 (Finsupp.single 0 w) ?_ ?_
    · rw [sqMap_val (a r) (b r) (Q.j T) ⟨_, hxm⟩ w rfl, ev_single_zero]
    · rw [sh_single_zero, map_zero, map_zero]
      rfl
end GlobalTheory.CompanionTheory.PolySes
