-- Prove2me | solution 3 for GlobalTheory.NablaDensity.spanAlg_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:25:06.347122+00:00
-- url     : https://prove2.me/submissions/c91eaaf7-40f4-436b-8e45-88861bca76cb

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_13.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
import Definitions.hex_28.hex_e5.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_FiniteDimensionalNablaSq
import Definitions.hex_2c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualWeylHighestWeightSpaceLineField
import Definitions.hex_8f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NablaSqEndomorphismEqSumGLOperators
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NablaDensity
variable (k : Type) [Field k] (N : ℕ) (lam : DomWeight N)
theorem solution (a : spanAlg k N lam) (v : nablaSq k N lam) :
    a • v = (a : Module.End k (nablaSq k N lam)) v := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Module.End; try unfold nablaSq; try unfold lam; first | rfl | ring | abel | norm_num | simp_all | grind)
