-- Prove2me | solution 1 for GlobalTheory.T.nonzero_dual_theta_relevant_so
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T03:26:21.491584+00:00
-- url     : https://prove2.me/submissions/e5cdab0f-7511-495e-ace0-460e9d0f2259

import Mathlib
import Definitions.hex_7e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroDualThetaRelevantSo
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroDualThetaRelevantSoStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_d5.hex_da.Thm_GlobalTheory_RelevantSpaceNonzero_nonZero_reG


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (V : Spc F E a) (V' : Spc F E a')
    (W : Spc F E (a + a')), IsTriple B G X om om' → IsTriple B (reG G V V' W) X om om' →
    (∃ Φ' ∈ PolData B (reG G V V' W).M' ⊓ (reG G V V' W).M'.So B.ψ B.τ₁, (reG G V V' W).M'.I om' Φ' ≠ 0) →
    ∃ Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, G.M'.I om' Φ' ≠ 0 := by
  first | exact @GlobalTheory.RelevantSpaceNonzero.nonZero_reG | exact GlobalTheory.RelevantSpaceNonzero.nonZero_reG | (intros; apply GlobalTheory.RelevantSpaceNonzero.nonZero_reG <;> assumption)
end _root_.GlobalTheory.T
