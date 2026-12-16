-- Prove2me | Theorems.hex_45.hex_6a.Thm_GlobalTheory_SubstIntertw_stdChar_inl
-- name    : GlobalTheory.SubstIntertw.stdChar_inl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:16:40.259492+00:00
-- url     : https://prove2.me/theorems/456ab53e-c3cb-55ad-bfb2-4fe626d0ec18
-- title:
--   Subst Intertw: std Char inl
-- statement:
--   The Subst Intertw construction uses the std Char inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerIntertwinerScalar.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerIntertwinerScalar.lean#L25-L36

import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsWeilFormulas
import Definitions.hex_09.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZero
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerIntertwinerScalar
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory.SWLit
noncomputable section
open GroundTheory.Global
open GlobalTheory GlobalTheory.SubstIntertw
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.SubstIntertw.stdChar_inl (z : InfiniteAdeleRing F) :
    Complex.exp (-(2 * Real.pi * Complex.I) *
      (Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (evI F (infiniteAdeleInl z : AF F)) : ℝ)) =
      (adelicChar F (infiniteAdeleInl z) : ℂ) := by sorry
