-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.hecke_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:49:16.085511+00:00
-- url     : https://prove2.me/submissions/64dc9f93-b356-4e33-b82d-fd62444e9fae

import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Definitions.hex_dd.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_Lemmas
import Theorems.hex_4c.hex_cb.Thm_PositivityTheory_KB_JoinReconstruction_intP_Hk
import Theorems.hex_20.hex_a4.Thm_PositivityTheory_KB_JoinReconstruction_intP_pb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
section Lemmas
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
private theorem continuousOn_Hk_of_continuousOn {k : ℕ} (q : GK L N) {ω : Form (HS L N) k} (hc : ContinuousOn ω (Pos L N)) :
    ContinuousOn (Hk q ω) (Pos L N) := by
  have hpb : ∀ g : Gp L N, ContinuousOn (pb g ω) (Pos L N) := by
    intro g
    have ha : ContinuousOn (fun h => ω (actL g h)) (Pos L N) :=
      hc.comp (actL g).continuous.continuousOn fun h hh => (g • (⟨h, hh⟩ : Pos L N)).2
    unfold pb
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (actL g)).continuous.comp_continuousOn ha
  unfold Hk mn
  by_cases hfin : Finite (Quotient (QuotientGroup.rightRel (Sg q)))
  · haveI := Fintype.ofFinite (Quotient (QuotientGroup.rightRel (Sg q)))
    simp only [finsum_eq_sum_of_fintype]
    exact ContinuousOn.const_smul (continuousOn_finset_sum _ fun c _ => hpb _) ((((Sg q).index : ℕ) : ℝ)⁻¹)
  · have hinf : Infinite (Gm L N ⧸ Sg q) := by
      rw [← not_finite_iff_infinite]
      intro hf
      exact hfin (Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel (Sg q)).symm)
    have h0 : (Sg q).index = 0 := Subgroup.index_eq_zero_iff_infinite.2 hinf
    simp only [h0, Nat.cast_zero, _root_.inv_zero, zero_smul]
    exact continuousOn_const
end Lemmas
end PositivityTheory.KB.JoinReconstruction
end
end

set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution {k : ℕ} (q : GK L N) {ω : Form (HS L N) (k + 1)} (hω : ContinuousOn ω (Pos L N)) (r : ℕ)
    (y : Fin (k + 2) → GK L N) :
    (hecke (toK L N) (MonoidHom.id (GK L N)) q)^[r] (fun y => intP ω fun j => toP L N (y j) • one L N) y =
      intP ((Hk q)^[r] ω) fun j => toP L N (y j) • one L N := by
  have step : ∀ ω' : Form (HS L N) (k + 1), ContinuousOn ω' (Pos L N) →
      hecke (toK L N) (MonoidHom.id (GK L N)) q
          (fun y : Fin (k + 2) → GK L N => intP ω' fun j => toP L N (y j) • one L N) =
        fun y : Fin (k + 2) → GK L N => intP (Hk q ω') fun j => toP L N (y j) • one L N := by
    intro ω' hc
    funext y
    rw [intP_Hk q hc]
    unfold hecke mn Sg
    congr 1
    refine finsum_congr fun c => ?_
    simp only [MonoidHom.id_apply]
    rw [intP_pb]
    congr 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul]
  have hcont : ∀ n, ContinuousOn ((Hk q)^[n] ω) (Pos L N) := by
    intro n
    induction n with
    | zero => exact hω
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact continuousOn_Hk_of_continuousOn q ih
  have hall : ∀ n, (hecke (toK L N) (MonoidHom.id (GK L N)) q)^[n]
        (fun y : Fin (k + 2) → GK L N => intP ω fun j => toP L N (y j) • one L N) =
      fun y : Fin (k + 2) → GK L N => intP ((Hk q)^[n] ω) fun j => toP L N (y j) • one L N := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih, step _ (hcont n)]
  exact congrFun (hall r) y
end PositivityTheory.KB.JoinReconstruction
