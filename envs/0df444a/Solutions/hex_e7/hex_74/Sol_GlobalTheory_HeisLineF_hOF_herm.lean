-- Prove2me | solution 1 for GlobalTheory.HeisLineF.hOF_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:52:45.724255+00:00
-- url     : https://prove2.me/submissions/67e39031-191a-43fa-8769-b2971b1b75da

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_61.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCMRealLineAddNoPhase
import Theorems.hex_9c.hex_13.Thm_GlobalTheory_HeisLineF_cAF_incAF
import Theorems.hex_e4.hex_bf.Thm_GlobalTheory_HeisLineF_cAF_cAF
import Theorems.hex_cc.hex_b2.Thm_GlobalTheory_HeisLineF_herm_sum
import Theorems.hex_b8.hex_71.Thm_GlobalTheory_HeisLineF_inv_herm
import Theorems.hex_19.hex_52.Thm_GlobalTheory_OrientedHeis_herm_sum
import Theorems.hex_2d.hex_10.Thm_GlobalTheory_WeilVacMove_herm_sum
import Theorems.hex_3f.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowCoefficientBounds_herm_sum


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
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.HeisLineF
open Formalism.IndefR.DatumF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E)
namespace GlobalTheory.HeisLineF
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hS : IsHermND σ JS) (hT : IsHermND σ JT) (x y : WOF F E nS nT) :
    cAF σ (hOF σ JS JT x y) = hOF σ JS JT y x :=
  herm_sum (cAF σ) (cAF_cAF σ hσ) (fun i k => incAF F E (JS⁻¹ i k)) (fun i k => incAF F E (JT i k))
    (fun i k => by rw [cAF_incAF, inv_herm σ hS]) (fun i k => by rw [cAF_incAF, hT.1 k i]) x y
end GlobalTheory.HeisLineF
