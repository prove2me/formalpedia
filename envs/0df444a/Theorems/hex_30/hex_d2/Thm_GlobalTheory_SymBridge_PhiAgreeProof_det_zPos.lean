-- Prove2me | Theorems.hex_30.hex_d2.Thm_GlobalTheory_SymBridge_PhiAgreeProof_det_zPos
-- name    : GlobalTheory.SymBridge.PhiAgreeProof.det_zPos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:21:10.901617+00:00
-- url     : https://prove2.me/theorems/30d2f28e-6b6a-5387-a8f6-32090abfab14
-- title:
--   Phi Agree Proof: det z Pos
-- statement:
--   The Phi Agree Proof construction uses the det z Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelTestFunctionsAgreeRationalPoints.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelTestFunctionsAgreeRationalPoints.lean#L81-L88

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_a2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionChainLatticeEntriesAgreeStatement
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_23.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainPatternIteratedStatement
import Definitions.hex_f9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedFormStatement
import Definitions.hex_c2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedLevelPatternToFramePlacesStatement
import Definitions.hex_8a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedLevelPatternOfFramePlacesStatement
import Definitions.hex_9a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelCharacterByResidueCharacterStatement
import Definitions.hex_84.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelTestFunctionsAgreeRationalPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.PhiAgreeProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SymBridge.PhiAgreeProof.det_zPos {E : Type} [CommRing E] (ι : E →+* k) (κ l τ j : ℕ) (M : ℕ → ℕ → E) :
    (Matrix.of fun a b : Ix (Fin κ ⊕ Fin l) (Fin τ) j => ι (M (zPos a) (zPos b))).det =
      ι (Matrix.of fun p p' : Fin (κ + l + j * τ) => M p p').det := by sorry
