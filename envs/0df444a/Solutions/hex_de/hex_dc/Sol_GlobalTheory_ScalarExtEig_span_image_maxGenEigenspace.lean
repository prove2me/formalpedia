-- Prove2me | solution 1 for GlobalTheory.ScalarExtEig.span_image_maxGenEigenspace
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:16:36.984909+00:00
-- url     : https://prove2.me/submissions/5efdbbd5-1194-4e1a-a01f-bb0f0812792d

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigAtInfRangeNeBotOfMemSpan
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanImageMaxGenEigenspace
import Theorems.hex_63.hex_fe.Thm_GlobalTheory_ScalarExtEig_finiteDimensional_W
import Theorems.hex_06.hex_a0.Thm_GlobalTheory_ScalarExtEig_finiteDimensional_of_basis
import Theorems.hex_7d.hex_af.Thm_GlobalTheory_ScalarExtEig_finrank_W
import Theorems.hex_af.hex_26.Thm_GlobalTheory_ScalarExtEig_span_image_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Col
open GlobalTheory GlobalTheory.ScalarExtEig
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
  {σ : K →+* ℂ} (j : V →ₛₗ[σ] W)
variable {ι : Type} [Finite ι] (b : Module.Basis ι K V)
theorem solution (hli : LinearIndependent ℂ (fun k => j (b k)))
    (hsp : Submodule.span ℂ (Set.range fun k => j (b k)) = ⊤) (f : Module.End K V)
    (fC : Module.End ℂ W) (hf : ∀ v, j (f v) = fC (j v)) (a : K) :
    Submodule.span ℂ (j '' (f.maxGenEigenspace a : Set V)) = fC.maxGenEigenspace (σ a) := by
  haveI := finiteDimensional_of_basis b
  haveI := finiteDimensional_W j b hli hsp
  have key : ∀ (k : ℕ) (v : V),
      ((fC - σ a • (1 : Module.End ℂ W)) ^ k) (j v) = j (((f - a • (1 : Module.End K V)) ^ k) v) := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ← ih]
      congr 1
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
        map_smulₛₗ, hf]
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat,
    Module.End.genEigenspace_nat, finrank_W j b hli hsp]
  exact span_image_ker j b hli hsp _ _ (fun v => (key _ v).symm)
