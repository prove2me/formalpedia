-- Prove2me | Theorems.hex_0e.hex_62.Thm_GlobalTheory_ArchWeilCont_continuous_locOpInf_rho
-- name    : GlobalTheory.ArchWeilCont.continuous_locOpInf_rho
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:28.526309+00:00
-- url     : https://prove2.me/theorems/0e626776-6b1f-5324-87e8-94acf1d5e2c2
-- title:
--   Arch Weil Cont: continuous loc Op Inf rho
-- statement:
--   The Arch Weil Cont construction uses the continuous loc Op Inf rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartProduct.lean#L105-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartProduct.lean#L105-L120

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProduct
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ArchWeilCont
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.ArchUniq Classical

theorem GlobalTheory.ArchWeilCont.continuous_locOpInf_rho {V : Type} [AddCommGroup V] [Module (AF F) V] {Bf : V → V → AF F} (co : Darboux Bf κ)
    {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (u : V) :
    Continuous fun f : SInf F κ => locOpInf (co.rho ψ (partInf F u)) f := by sorry
