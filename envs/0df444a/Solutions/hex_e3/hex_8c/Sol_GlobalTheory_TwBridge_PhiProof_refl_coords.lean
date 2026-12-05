-- Prove2me | solution 1 for GlobalTheory.TwBridge.PhiProof.refl_coords
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:39:05.751375+00:00
-- url     : https://prove2.me/submissions/dcbf75dc-4ef3-43f0-8422-b40590d02294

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
theorem solution {k : Type} [Field k] {ι n' : Type*} [Fintype ι] [DecidableEq ι] [Fintype n'] [DecidableEq n']
    {ι' : Type*} {c' : ℕ} (ord' : ι' ≃ n' ⊕ Fin c') (x : Matrix ι (n' ⊕ Fin c') k) (a : ι) (b : ι') :
    (LatFrame.refl k ι).coords (plainFrame ord') x a b = x a (ord' b) := by
  simp [LatFrame.coords, LatFrame.refl, plainFrame]
