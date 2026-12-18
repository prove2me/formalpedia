-- Prove2me | Theorems.hex_3b.hex_42.Thm_GlobalTheory_ThK_EvFunProps_locOp_rho_comm
-- name    : GlobalTheory.ThK.EvFunProps.locOp_rho_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:03:05.372832+00:00
-- url     : https://prove2.me/theorems/3b420ce2-ff6f-5829-ad7a-bd37178e99dd
-- title:
--   Ev Fun Props: loc Op rho comm
-- statement:
--   The Ev Fun Props construction uses the loc Op rho comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalEigenTriples.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalEigenTriples.lean#L21-L43

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_ab.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPublished
import Definitions.hex_57.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceFirstOfPrintsStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_2a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFixesIsotropicVectorStatement
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenTriples
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvFunProps
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.EvFunProps.locOp_rho_comm (hA : ActsEx) {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {B : Base F E} {M : Model σ X W}
    {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ} (hP : IsPair B M χX χW om r s r' s') {v : Pl F}
    {q : UA σ X.J} (hq : q ∈ UAt σ X (evFin F v)) {w : Matrix (Fin n) (Fin d) (AE F E)} (hw : mat q * w = w)
    {ψ : (Fin n × Fin d → Fv F v) → ℂ} (hψ : ψ ∈ SB (Fin n × Fin d → Fv F v)) :
    locOp v (M.co.rho B.ψ (partFin v w)) (locOp v (om (q, 1)) ψ) =
      locOp v (om (q, 1)) (locOp v (M.co.rho B.ψ (partFin v w)) ψ) := by sorry
