-- Prove2me | solution 1 for GlobalTheory.HeisThetaF.continuous_symplOHF_left
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T16:01:53.408263+00:00
-- url     : https://prove2.me/submissions/7758869a-b383-45d5-a903-f40cf42ec6d7

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.HeisThetaF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {xi0 : E}
theorem solution (y : WOF F E nS nT) : Continuous fun x => symplOHF σ JS JT xi0 x y := by
  have hadd : ∀ x x' : WOF F E nS nT,
      symplOHF σ JS JT xi0 (x + x') y = symplOHF σ JS JT xi0 x y + symplOHF σ JS JT xi0 x' y := by
    intro x x'
    have h : hOF σ JS JT (x + x') y = hOF σ JS JT x y + hOF σ JS JT x' y := by
      simp only [hOF, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    simp only [symplOHF, symplOF, h, mul_add, map_add]
  have hsmul : ∀ (c : AF F) (x : WOF F E nS nT),
      symplOHF σ JS JT xi0 (c • x) y = c * symplOHF σ JS JT xi0 x y := by
    intro c x
    have h : hOF σ JS JT (c • x) y = c • hOF σ JS JT x y := by
      simp only [hOF, Matrix.smul_apply, Finset.smul_sum, mul_smul_comm]
    simp only [symplOHF, symplOF, h, mul_smul_comm, map_smul, smul_eq_mul]
    ring
  let f : WOF F E nS nT →ₗ[AF F] AF F :=
    { toFun := fun x => symplOHF σ JS JT xi0 x y
      map_add' := hadd
      map_smul' := fun c x => by simpa using hsmul c x }
  have h1 : IsModuleTopology (AF F) (AEF F E) := ⟨rfl⟩
  have h2 : IsModuleTopology (AF F) (Fin nS → AEF F E) := inferInstance
  have h3 : IsModuleTopology (AF F) (Fin nT → Fin nS → AEF F E) := inferInstance
  have h4 : IsModuleTopology (AF F) (WOF F E nS nT) := h3
  exact IsModuleTopology.continuous_of_linearMap f
