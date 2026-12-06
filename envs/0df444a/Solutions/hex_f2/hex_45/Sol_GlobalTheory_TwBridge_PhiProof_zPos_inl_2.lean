-- Prove2me | solution 2 for GlobalTheory.TwBridge.PhiProof.zPos_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:26:15.613108+00:00
-- url     : https://prove2.me/submissions/0e0bdfb4-4add-4fdf-9726-bf5fdc6f1447

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionChainLatticeEntriesAgree
import Definitions.hex_95.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricTestFunctionsAgreeRationalPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.PhiProof
open GlobalTheory.SymBridge
variable {E K k : Type} [Field E] [NumberField E] [Field K]
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.TwBridge.PhiProof
theorem _root_.solution {κ l τ j : ℕ} (a : Fin κ ⊕ Fin l) :
    zPos (κ := κ) (τ := τ) (l := l) (j := j) (Sum.inl a) = lPos a := by
  rcases a with i | i <;> rfl
end GlobalTheory.TwBridge.PhiProof
