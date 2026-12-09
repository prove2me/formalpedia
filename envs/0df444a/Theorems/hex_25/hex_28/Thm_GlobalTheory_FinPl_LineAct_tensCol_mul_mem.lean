-- Prove2me | Theorems.hex_25.hex_28.Thm_GlobalTheory_FinPl_LineAct_tensCol_mul_mem
-- name    : GlobalTheory.FinPl.LineAct.tensCol_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:06:56.954715+00:00
-- url     : https://prove2.me/theorems/25284098-3bfa-5653-a466-bfcb6b2e8644
-- title:
--   Line Act: tens Col mul mem
-- statement:
--   The Line Act construction uses the tens Col mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceHeisenbergActionLineModulationTranslat.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceHeisenbergActionLineModulationTranslat.lean#L68-L75

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualPickDot
import Definitions.hex_47.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUnique
import Definitions.hex_ae.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceStdCharContinuousNontrivialStatement
import Definitions.hex_8f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousCharactersLocallyConstantNonarchLocalF
import Definitions.hex_23.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NegHalfPointTranslatesLastFrameRowStatement
import Definitions.hex_7b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KappaSplitHalfPointMultipliesByCharacterStatement
import Definitions.hex_37.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KappaConjugateHalfPointTranslatesLastColumnStatement
import Definitions.hex_8e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateHalfPointNegMultipliesByCharacterStatement
import Definitions.hex_a4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHeisenbergActionLineModulationTranslat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.FinPl
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LineAct
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem GlobalTheory.FinPl.LineAct.tensCol_mul_mem {Ψ : Matrix n n' k → ℂ} {a g : (n → k) → ℂ} (hg : IsLocallyConstant g)
    (h : tensCol Ψ a ∈ SB (Matrix n (n' ⊕ Fin 1) k)) :
    tensCol Ψ (fun y => g y * a y) ∈ SB (Matrix n (n' ⊕ Fin 1) k) := by sorry
