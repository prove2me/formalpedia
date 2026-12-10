-- Prove2me | Theorems.hex_0a.hex_ed.Thm_GlobalTheory_WtSplit_le_span_sup_span
-- name    : GlobalTheory.WtSplit.le_span_sup_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T11:37:22.738748+00:00
-- url     : https://prove2.me/theorems/0aed43cc-256d-5ad8-a668-0a4e27bcf574
-- title:
--   Wt Split: le span sup span
-- statement:
--   The Wt Split construction uses the le span sup span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAThetaUnramified.lean#L43-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAThetaUnramified.lean#L43-L94

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteWeightComplementaryArchimedeanSchwarStatement
import Definitions.hex_78.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeSpaceFiniteDimensionalStatement
import Definitions.hex_5c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionFockDegreeFormulaStatement
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeLeSpanInvariantVectorsStatement
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingMulOfAdaptedPlaneStatement
import Definitions.hex_26.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaUnramified
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.WtSplit
open Module

theorem GlobalTheory.WtSplit.le_span_sup_span {P : Type} [AddCommGroup P] [Module ℂ P] (V : Submodule ℂ P) [FiniteDimensional ℂ V]
    {ι : Type} (A : ι → End ℂ P) (lam : ι → ℂ) (hmap : ∀ i, ∀ x ∈ V, A i x ∈ V)
    (hcomm : ∀ i j, ∀ x ∈ V, A i (A j x) = A j (A i x))
    (hss : ∀ i, V ≤ Submodule.span ℂ {x | x ∈ V ∧ ∃ c : ℂ, A i x = c • x}) :
    V ≤ Submodule.span ℂ {x | x ∈ V ∧ ∀ i, A i x = lam i • x} ⊔
      Submodule.span ℂ {x | x ∈ V ∧ ∃ i, ∃ c : ℂ, c ≠ lam i ∧ A i x = c • x} := by sorry
