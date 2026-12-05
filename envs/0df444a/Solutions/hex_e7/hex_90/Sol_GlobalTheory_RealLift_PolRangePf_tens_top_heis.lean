-- Prove2me | solution 1 for GlobalTheory.RealLift.PolRangePf.tens_top_heis
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:56:57.391818+00:00
-- url     : https://prove2.me/submissions/2c5ea5ff-9580-43ce-80bd-26dc6eb4d944

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_48.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanAdeleCMPrescribedEmbeddingValueStatement
import Definitions.hex_6a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVariableMultiplicationMemSpanHeisenbergOperaStatement
import Definitions.hex_08.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiTensorMvPolynomialSubmoduleEqTopOfOneMulXStatement
import Definitions.hex_7d.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHeisenbergOperatorISignatureConjApplyOneStatement
import Definitions.hex_6e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLaws
import Theorems.hex_1f.hex_54.Thm_GlobalTheory_RealLift_PolRangePf_mulX_mem_span
import Theorems.hex_db.hex_fe.Thm_GlobalTheory_RealLift_PolRangePf_tens_top
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.RealLift.PolRangePf
section Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
private theorem portHelpercab8442cd942 (w : ι) (L : Module.End ℂ (V w)) :
    atPl w L = PiTensorProduct.mapMultilinear ℂ V V (Function.update (fun i => (LinearMap.id : V i →ₗ[ℂ] V i)) w L) := rfl
end Tensor
end GlobalTheory.RealLift.PolRangePf
end
end


section
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.RealLift.PolRangePf
section Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
private theorem portHelperb2c3892db0e1 (w : ι) (L L' : Module.End ℂ (V w)) : atPl w (L + L') = atPl w L + atPl w L' := by
  simp only [GlobalTheory.RealLift.PolRangePf.portHelpercab8442cd942, MultilinearMap.map_update_add]
end Tensor
end GlobalTheory.RealLift.PolRangePf
end
end


section
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.RealLift.PolRangePf
section Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
private theorem portHelperb32781f34f26 (w : ι) (c : ℂ) (L : Module.End ℂ (V w)) : atPl w (c • L) = c • atPl w L := by
  simp only [GlobalTheory.RealLift.PolRangePf.portHelpercab8442cd942, MultilinearMap.map_update_smul]
end Tensor
end GlobalTheory.RealLift.PolRangePf
end
end


section
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.RealLift.PolRangePf
section Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
private theorem portHelper790405071df8 (w : ι) : atPl w (0 : Module.End ℂ (V w)) = 0 := by
  simp only [GlobalTheory.RealLift.PolRangePf.portHelpercab8442cd942, MultilinearMap.map_update_zero]
end Tensor
end GlobalTheory.RealLift.PolRangePf
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.PolRangePf

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}
    (N : Submodule ℂ (⨂[ℂ] _ : ι, Formalism.BasicNotions.TH.Pol P Q R S))
    (h1 : PiTensorProduct.tprod ℂ (fun _ => (1 : Formalism.BasicNotions.TH.Pol P Q R S)) ∈ N)
    (hN : ∀ w c, ∀ T ∈ N, atPl w (heisOp (P := P) (Q := Q) (R := R) (S := S) c) T ∈ N) : N = ⊤ := by
  refine tens_top N h1 fun w l T hT => ?_
  let K : Submodule ℂ (Module.End ℂ (Formalism.BasicNotions.TH.Pol P Q R S)) :=
    { carrier := {L | ∀ T ∈ N, atPl w L T ∈ N}
      add_mem' := fun {a b} ha hb T hT => by
        rw [GlobalTheory.RealLift.PolRangePf.portHelperb2c3892db0e1, LinearMap.add_apply]; exact N.add_mem (ha T hT) (hb T hT)
      zero_mem' := fun T _ => by rw [GlobalTheory.RealLift.PolRangePf.portHelper790405071df8]; exact N.zero_mem
      smul_mem' := fun c a ha T hT => by rw [GlobalTheory.RealLift.PolRangePf.portHelperb32781f34f26, LinearMap.smul_apply]; exact N.smul_mem c (ha T hT) }
  have hK : Submodule.span ℂ (Set.range (heisOp (P := P) (Q := Q) (R := R) (S := S))) ≤ K :=
    Submodule.span_le.2 (by rintro _ ⟨c, rfl⟩; exact hN w c)
  exact hK (mulX_mem_span l) T hT
