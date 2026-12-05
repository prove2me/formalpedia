-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DTheta.ioOK_of_chain
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:16:41.644815+00:00
-- url     : https://prove2.me/submissions/0ce3acbf-9d48-4e3f-b90a-30d08e9fd9c9

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Theorems.hex_70.hex_b7.Thm_GlobalTheory_Mem_R3_DTheta_cc_eq
import Theorems.hex_7d.hex_82.Thm_GlobalTheory_Mem_R3_DTheta_ioC_val
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_Mem_R3_DTheta_ioX_val
import Theorems.hex_7d.hex_4c.Thm_GlobalTheory_Mem_R3_DTheta_isIo_transfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DTheta
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
theorem solution (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R)
    (hch : R.IsChain) (b : Bool) (μ : D.what₂.Tup) : (toChainReal R F tupT hm hTop).IoOK b μ := by
  refine ⟨fun k hk => ?_, fun _ => ?_⟩
  · refine isIo_transfer (hch.ioY (tupT μ) k hk) fun y => ?_
    have hy : y.1 ∈ R.CC (tupT μ) (k + 1) := by
      rw [← cc_eq R F tupT hm hTop b μ (k + 1) (by omega)]; exact y.2
    exact ⟨⟨y.1, hy⟩, rfl, ioC_val R F tupT hm hTop b μ k (by omega) y hy⟩
  · refine isIo_transfer (hch.ioX (tupT μ)) fun y => ?_
    have hy : y.1 ∈ LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX (tupT μ)).e) := by
      rw [hTop (tupT μ)]; exact y.2
    exact ⟨⟨y.1, hy⟩, rfl, ioX_val R F tupT hm hTop b μ y hy⟩
