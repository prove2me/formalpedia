-- Prove2me | solution 1 for GlobalTheory.DblEval.partL_partR_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:14:25.144481+00:00
-- url     : https://prove2.me/submissions/f69c6536-ce7c-4a43-ac82-08c207b02d16

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_c9.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzConjMemStatement
import Definitions.hex_72.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLocalOperatorStatement
import Definitions.hex_f8.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorLeftPartialPureStatement
import Definitions.hex_c7.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorRightPartialPureStatement
import Definitions.hex_f5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionFirst
import Theorems.hex_7f.hex_07.Thm_GlobalTheory_DblEval_partL_partR_mt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DblEval
variable {R : Type} [CommRing R] [Invertible (2 : R)] {Wt : Type} [AddCommGroup Wt] [Module R Wt] {Bf : Wt → Wt → R}
  {κ κ₁ κ' κ₁' : Type} [Fintype κ] [Fintype κ']
namespace GlobalTheory.DblEval
theorem _root_.solution (e : ((κ → R) → ℂ) →ₗ[ℂ] (κ₁ → R) → ℂ) (D : Darboux Bf κ') (ψ : AddChar R ℂ) (w : Wt)
    (Φ : (κ ⊕ κ' → R) → ℂ) : partL e (partR (D.rho ψ w) Φ) = partR (D.rho ψ w) (partL e Φ) :=
  partL_partR_mt e (fun x => ψ (x ⬝ᵥ (D.e w).2 + ⅟(2 : R) * ((D.e w).1 ⬝ᵥ (D.e w).2))) (D.e w).1 Φ
end GlobalTheory.DblEval
