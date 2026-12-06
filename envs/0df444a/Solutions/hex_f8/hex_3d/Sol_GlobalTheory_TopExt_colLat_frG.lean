-- Prove2me | solution 1 for GlobalTheory.TopExt.colLat_frG
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:09:07.896313+00:00
-- url     : https://prove2.me/submissions/14e0f189-f57e-48b0-a127-3eb1126adf42

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_1e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLattice
import Theorems.hex_fa.hex_86.Thm_GlobalTheory_TopExt_frM_iC
import Theorems.hex_f5.hex_42.Thm_GlobalTheory_TopExt_frM_iL
import Theorems.hex_48.hex_ea.Thm_GlobalTheory_TopExt_ixE_inl
import Theorems.hex_4d.hex_c9.Thm_GlobalTheory_TopExt_ixE_inr
import Theorems.hex_10.hex_a5.Thm_GlobalTheory_TopExt_mem_lat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
theorem solution (d : HermitianOrthogonalExtensionData A B 1 1) (f : GL (Fin A.rank) D.host.E) (hf : cT σ f.1 * A.gram * f.1 = 1) :
    colLat (frG d f.1 hf) = d.lat (colLat f) fun _ => 1 := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨x, rfl⟩ := (ixE d).surjective j
    rcases x with k | p
    · refine (mem_lat d _ _).2 ⟨fun a => f.1 a k, Submodule.subset_span ⟨k, rfl⟩, 0, zero_mem _, ?_⟩
      funext i
      show frM d f.1 i _ = _
      rw [ixE_inl, frM_iC, Matrix.mulVec_zero, add_zero]
      rfl
    · refine (mem_lat d _ _).2 ⟨0, zero_mem _, 1, fun _ => (FractionalIdeal.mem_one_iff _).2 ⟨1, map_one _⟩, ?_⟩
      funext i
      show frM d f.1 i _ = _
      rw [ixE_inr, frM_iL, Matrix.mulVec_zero, zero_add]
      simp [Matrix.mulVec, dotProduct]
  · rintro _ ⟨y, hy, u, hu, rfl⟩
    refine add_mem ?_ ?_
    · refine Submodule.span_induction (p := fun y _ => emb d *ᵥ y ∈ colLat (frG d f.1 hf)) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨k, rfl⟩
        refine Submodule.subset_span ⟨Formalism.L2.Col.Br.iC d.rank.symm k, ?_⟩
        funext i
        show frM d f.1 i _ = _
        rw [frM_iC]
        rfl
      · rw [Matrix.mulVec_zero]; exact zero_mem _
      · intro x y _ _ hx hy
        rw [Matrix.mulVec_add]; exact add_mem hx hy
      · intro s x _ hx
        rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ s hx
    · obtain ⟨o, ho⟩ := (FractionalIdeal.mem_one_iff _).1 (hu 0)
      have : d.a *ᵥ u = o • (fun i => (frG d f.1 hf).1 i (Formalism.L2.Col.Br.iL d.rank.symm)) := by
        funext i
        show _ = o • frM d f.1 i _
        rw [frM_iL, Algebra.smul_def, ho, mul_comm]
        simp [Matrix.mulVec, dotProduct]
      rw [this]
      exact Submodule.smul_mem _ o (Submodule.subset_span ⟨_, rfl⟩)
