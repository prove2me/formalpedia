-- Prove2me | solution 1 for GlobalTheory.AdSpan.pureTensorO_reF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:16:13.850504+00:00
-- url     : https://prove2.me/submissions/27593b99-6756-456d-9240-c28042f63c41

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_44.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorsReframeSource
import Theorems.hex_fd.hex_5a.Thm_GlobalTheory_AdSpan_Refock_tauFrame_mul_tauFrameInv
import Theorems.hex_4a.hex_58.Thm_GlobalTheory_AdSpan_Refock_gramAt_reS
import Theorems.hex_09.hex_e3.Thm_GlobalTheory_AdSpan_Refock_conjTranspose_gram_congruence_cancel
import Theorems.hex_cc.hex_47.Thm_P2M_GlobalTheory_AdSpan_Refock_pureTensorL_comm__4cc861fa8ad4
import Theorems.hex_f6.hex_6d.Thm_GlobalTheory_AdSpan_Refock_aPlusAll_reF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdSpan
open Refock
namespace GlobalTheory.AdSpan
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V), ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D), IsInfFam θ → ∀ BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ, ∃ BS' : D.what₂.Tau → Matrix (Fin (reS S b).rank) (Fin (reS S b).rank) ℂ, (∀ τ, (BS' τ)ᴴ * gramAt D (reS S b) τ * BS' τ = (BS τ)ᴴ * gramAt D S τ * BS τ) ∧ ∀ (sT BT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (f : WO S T → ℂ) (P : MvPolynomial (FVar D T.rank S.rank) ℂ), pureTensorO ψ θ (reS S b) T (fun _ => 1) sT BS' BT (reF S T b f) P = reF S T b (pureTensorO ψ θ S T (fun _ => 1) sT BS BT f P) := by
  intro D S T b ψ θ hθ BS
  refine ⟨fun τ => (frPinv S b).map (tauE D τ) * BS τ, fun τ => ?_, fun sT BT f P => ?_⟩
  · rw [gramAt_reS b τ]
    exact conjTranspose_gram_congruence_cancel _ _ _ _ (tauFrame_mul_tauFrameInv b τ)
  · exact pureTensorL_comm' _ _ (reF S T b) (fun k g => aPlusAll_reF b ψ hθ sT BT BS k g) f P
end GlobalTheory.AdSpan
