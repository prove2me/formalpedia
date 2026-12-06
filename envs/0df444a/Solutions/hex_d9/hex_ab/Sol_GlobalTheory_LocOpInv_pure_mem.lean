-- Prove2me | solution 1 for GlobalTheory.LocOpInv.pure_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:28:06.728477+00:00
-- url     : https://prove2.me/submissions/4d49c397-a2c8-4d2f-9a95-b010bfea68fa

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_fb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBijectionRightInverseStatement
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_89.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedTensorLocalOperatorsStatement
import Definitions.hex_b0.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorsProductCompatibleStatement
import Definitions.hex_69.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorsProductExtendStatement
import Definitions.hex_ae.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorInverseLocal
import Theorems.hex_73.hex_b7.Thm_GlobalTheory_TensUniq_pure_mem_schA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval
noncomputable section
open GlobalTheory GlobalTheory.LocOpInv
namespace GlobalTheory.LocOpInv
theorem _root_.solution {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (f : SInf F κ)
    (φ : ∀ v : Pl F, (κ → Fv F v) → ℂ) (hSB : ∀ v, φ v ∈ SB (κ → Fv F v))
    (hstd : ∀ᶠ v in cofinite, φ v = stdInd F κ v) : pure f φ ∈ schA F κ :=
  GlobalTheory.TensUniq.pure_mem_schA f φ hSB hstd
end GlobalTheory.LocOpInv
