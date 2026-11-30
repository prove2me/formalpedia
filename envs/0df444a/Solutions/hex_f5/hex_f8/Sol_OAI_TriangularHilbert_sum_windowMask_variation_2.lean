-- Prove2me | solution 2 for OAI.TriangularHilbert.sum_windowMask_variation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T04:47:16.065874+00:00
-- url     : https://prove2.me/submissions/5191558b-8ef0-4e36-9f2e-d3f44ea96aa1

-- Generated from openai/math@1581d4c lean/OAI/Analysis/TriangularHilbert/Switch.lean:L49-L62
-- (upload_full_project.md Phase 4): solution for node OAI.TriangularHilbert.sum_windowMask_variation. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_7e.hex_52.Def_TriangularHilbert
import Definitions.hex_a9.hex_bb.Def_OAI_Analysis_TriangularHilbert_Gaussian
import Definitions.hex_3c.hex_48.Def_OAI_Analysis_TriangularHilbert_MeshMass
import Definitions.hex_d6.hex_ef.Def_OAI_Analysis_TriangularHilbert_GaussianMoments
import Definitions.hex_36.hex_9d.Def_OAI_Analysis_TriangularHilbert_SignedWindowScalar
import Definitions.hex_4d.hex_c5.Def_OAI_Analysis_TriangularHilbert_MatrixSupport
import Definitions.hex_11.hex_d8.Def_OAI_Analysis_TriangularHilbert_Support
import Definitions.hex_91.hex_b7.Def_OAI_Analysis_TriangularHilbert_WeightedGram
import Definitions.hex_ee.hex_c8.Def_OAI_Analysis_TriangularHilbert_WeightedStar
import Definitions.hex_0e.hex_86.Def_OAI_Analysis_TriangularHilbert_GroupedGaussian
import Definitions.hex_e8.hex_ac.Def_OAI_Analysis_TriangularHilbert_HeatStar
import Definitions.hex_fc.hex_f4.Def_OAI_Analysis_TriangularHilbert_HeatCost
import Definitions.hex_50.hex_0a.Def_OAI_Analysis_TriangularHilbert_NormBounds
import Definitions.hex_fa.hex_50.Def_OAI_Analysis_TriangularHilbert_HeatInsert
import Definitions.hex_fc.hex_fc.Def_OAI_Analysis_TriangularHilbert_GaussianDom
import Definitions.hex_ab.hex_d4.Def_OAI_Analysis_TriangularHilbert_PlaneChart
import Definitions.hex_8d.hex_19.Def_OAI_Analysis_TriangularHilbert_PlaneDom
import Definitions.hex_a0.hex_04.Def_OAI_Analysis_TriangularHilbert_HeatBound
import Definitions.hex_19.hex_7b.Def_OAI_Analysis_TriangularHilbert_GramDeriv
import Definitions.hex_c4.hex_6a.Def_OAI_Analysis_TriangularHilbert_PlaneIntegral
import Definitions.hex_51.hex_1c.Def_OAI_Analysis_TriangularHilbert_PlaneDissipation
import Definitions.hex_6f.hex_e3.Def_OAI_Analysis_TriangularHilbert_SignedTraceOrder
import Definitions.hex_6b.hex_83.Def_OAI_Analysis_TriangularHilbert_MassPlane
import Definitions.hex_22.hex_0b.Def_OAI_Analysis_TriangularHilbert_SignedConvolution
import Definitions.hex_04.hex_e1.Def_OAI_Analysis_TriangularHilbert_RankJump
import Definitions.hex_47.hex_92.Def_OAI_Analysis_TriangularHilbert_ZeroStar
import Definitions.hex_dc.hex_55.Def_OAI_Analysis_TriangularHilbert_StarJump
import Definitions.hex_bc.hex_d8.Def_OAI_Analysis_TriangularHilbert_InitialAlgebra
import Definitions.hex_c2.hex_82.Def_OAI_Analysis_TriangularHilbert_InitialPlane
import Definitions.hex_aa.hex_58.Def_OAI_Analysis_TriangularHilbert_TotalJump
import Definitions.hex_e1.hex_8b.Def_OAI_Analysis_TriangularHilbert_IntWeak
import Definitions.hex_00.hex_b5.Def_OAI_Analysis_TriangularHilbert_StrongLayer
import Definitions.hex_09.hex_81.Def_OAI_Analysis_TriangularHilbert_IntMax
import Definitions.hex_0d.hex_95.Def_OAI_Analysis_TriangularHilbert_FiniteLineMax
import Definitions.hex_6f.hex_9b.Def_OAI_Analysis_TriangularHilbert_MeshJump
import Definitions.hex_4c.hex_06.Def_OAI_Analysis_TriangularHilbert_JumpScalar
import Definitions.hex_b2.hex_2b.Def_OAI_Analysis_TriangularHilbert_Switch

-- ---- from OAI.Analysis.TriangularHilbert.Switch ----
namespace OAI

section
namespace TriangularHilbert
open scoped BigOperators
noncomputable section

lemma windowMask_eq_sub (a b s : ℝ) (hab : a ≤ b) (A : ℂ) :
    windowMask a b s A = opening a s A-opening b s A := by
  unfold windowMask opening
  split_ifs <;> simp_all <;> linarith

lemma sum_opening_variation (t : ℕ → ℝ) (ht : Monotone t) (a : ℝ) (A : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range n, ‖opening a (t (k+1)) A-opening a (t k) A‖) =
      (if a ≤ t n then ‖A‖ else 0)-(if a ≤ t 0 then ‖A‖ else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    have hh := ht (Nat.le_succ n)
    have h0 := ht (Nat.zero_le n)
    unfold opening
    split_ifs <;> simp_all <;> linarith

lemma sum_windowMask_variation (t : ℕ → ℝ) (ht : Monotone t) (a b : ℝ) (hab : a ≤ b)
    (A : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range n, ‖windowMask a b (t (k+1)) A-windowMask a b (t k) A‖) ≤ 2*‖A‖ := by
  have hi := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range n) =>
    norm_sub_le (opening a (t (k+1)) A-opening a (t k) A)
      (opening b (t (k+1)) A-opening b (t k) A))
  have he (k : ℕ) : windowMask a b (t (k+1)) A-windowMask a b (t k) A =
      (opening a (t (k+1)) A-opening a (t k) A)-(opening b (t (k+1)) A-opening b (t k) A) := by
    rw [windowMask_eq_sub _ _ _ hab,windowMask_eq_sub _ _ _ hab]
    ring
  simp_rw [he]
  apply hi.trans
  rw [Finset.sum_add_distrib,sum_opening_variation t ht a A n,sum_opening_variation t ht b A n]
  split_ifs <;> linarith [norm_nonneg A]
end
end TriangularHilbert
end

end OAI

-- ---- platform node ----
open OAI OAI.TriangularHilbert
open scoped BigOperators


theorem solution : type_of% @_root_.OAI.TriangularHilbert.sum_windowMask_variation := @_root_.OAI.TriangularHilbert.sum_windowMask_variation
