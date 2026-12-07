-- Prove2me | solution 1 for GlobalTheory.ChainOnto.StepVecLawBoth.vecLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:04:02.867672+00:00
-- url     : https://prove2.me/submissions/92f03be3-d3d7-4323-9a5f-6f410bb81630

import Mathlib
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_9d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmegaQEmpty
import Definitions.hex_96.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPlacesDatumInvLeftMulTargetLevelStatement
import Definitions.hex_90.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftChainSplittingCharactersResidueUnramifiStatement
import Definitions.hex_b8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStepVectorTwoLevelLaw
import Theorems.hex_a7.hex_2e.Thm_GlobalTheory_ChainOnto_StepVecLawBoth_stepLevLawT
import Theorems.hex_64.hex_1e.Thm_GlobalTheory_ChainOnto_StepLevLaw_stepLevLaw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.StepVecLawBoth
namespace GlobalTheory.ChainOnto.StepVecLawBoth
theorem _root_.solution : ∀ D : D7, ForStep D fun _ _ s s' p => VecLaw p.ω (Lev.levG s.V s.β s.L) (Lev.levChi s.V s.β s.L)
    (Lev.levG s'.V s'.β s'.L) (fun κ => (Lev.levChi s'.V s'.β s'.L κ)⁻¹) p.f := by
  intro D _ c hc k hk s s' hs hs' p hp
  obtain ⟨ξ, f₀, hv⟩ := hp.vec
  refine ⟨fun κ hκ => (StepLevLaw.stepLevLaw D c hc ⟨k, hk⟩ s s' hs hs' p.ω hp.weil ξ f₀ p.f hv κ hκ).2, ?_⟩
  exact stepLevLawT D c hc k hk s s' hs hs' p.ω hp.weil ξ f₀ p.f hv
end GlobalTheory.ChainOnto.StepVecLawBoth
