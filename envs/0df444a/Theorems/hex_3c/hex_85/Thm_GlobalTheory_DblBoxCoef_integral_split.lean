-- Prove2me | Theorems.hex_3c.hex_85.Thm_GlobalTheory_DblBoxCoef_integral_split
-- name    : GlobalTheory.DblBoxCoef.integral_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:53:25.540678+00:00
-- url     : https://prove2.me/theorems/3c859797-7d06-5e33-8508-84cd74724a56
-- title:
--   Dbl Box Coef: integral split
-- statement:
--   The Dbl Box Coef construction uses the integral split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointGenericFibreRange.lean#L22-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointGenericFibreRange.lean#L22-L48

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesFactorizableRestrictionFinite
import Definitions.hex_9f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelArchimedeanUnipotentSupport
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergEigenDoubledCoordsProductFunction
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_32.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyRealSelfAnnihilatorAdeleCharacter
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_78.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointGenericFibreRange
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
noncomputable section
open GlobalTheory GlobalTheory.DblBoxCoef
open ComplexConjugate

theorem GlobalTheory.DblBoxCoef.integral_split {R κ κ₂ : Type} [AddCommGroup R] [TopologicalSpace R] [IsTopologicalAddGroup R]
    [LocallyCompactSpace R] [SecondCountableTopology R] [Fintype κ] [Fintype κ₂]
    [MeasurableSpace (κ₂ → R)] [BorelSpace (κ₂ → R)] [MeasurableSpace (κ → R)] [BorelSpace (κ → R)]
    (e : κ ⊕ κ ≃ κ₂) (μ : Measure (κ₂ → R)) [μ.IsAddHaarMeasure] (m : Measure (κ → R)) [m.IsAddHaarMeasure] :
    ∃ C : ℂ, ∀ P Q : (κ → R) → ℂ, ∫ x, P (fun i => x (e (.inl i))) * Q (fun i => x (e (.inr i))) ∂μ =
      C * ((∫ y, P y ∂m) * ∫ y, Q y ∂m) := by sorry
