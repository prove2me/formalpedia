-- Prove2me | Theorems.hex_0b.hex_24.Thm_GlobalTheory_TypeAsm_InjProof_fixedFrameOfWord_isotropicSpan_eq
-- name    : GlobalTheory.TypeAsm.InjProof.fixedFrameOfWord_isotropicSpan_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:00:22.209047+00:00
-- url     : https://prove2.me/theorems/0b243b36-ff53-5744-b57e-a86d5ec30938
-- title:
--   Inj Proof: fixed Frame Of Word isotropic Span eq
-- statement:
--   The Inj Proof construction uses the fixed Frame Of Word isotropic Span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TermDeterminedByFrameClassAndIsometry.lean#L161-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TermDeterminedByFrameClassAndIsometry.lean#L161-L168

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_62.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqCHolds
import Definitions.hex_c2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProofStatement
import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
import Definitions.hex_de.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermDeterminedByFrameClassAndIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.InjProof
open Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}

theorem GlobalTheory.TypeAsm.InjProof.fixedFrameOfWord_isotropicSpan_eq (u : D.what₂.Word) : (F0 X u).X = Xsp (lf D (X.Fu u)) := by sorry
