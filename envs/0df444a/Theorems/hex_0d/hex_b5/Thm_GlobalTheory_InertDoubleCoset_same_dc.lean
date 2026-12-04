-- Prove2me | Theorems.hex_0d.hex_b5.Thm_GlobalTheory_InertDoubleCoset_same_dc
-- name    : GlobalTheory.InertDoubleCoset.same_dc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:54:05.24616+00:00
-- url     : https://prove2.me/theorems/0db5620f-7a7b-55cb-ad02-fa60dd6120ac
-- title:
--   Inert Double Coset: same dc
-- statement:
--   The Inert Double Coset construction uses the same dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertPlaceHeckeDoubleCosetsInverseRepsLabel.lean#L163-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertPlaceHeckeDoubleCosetsInverseRepsLabel.lean#L163-L196

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLift
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralFiniteAdelesTensorIffLocalOrdersStatement
import Definitions.hex_d4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitarStatement
import Definitions.hex_86.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabilisesCompletedLatticeIffLocalMatrixIntegralStatement
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisorsStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertAtOfUniqueUnramifiedPrimeStatement
import Definitions.hex_02.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsComplexConjIsometryInertCompletionStatement
import Definitions.hex_ec.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingEquivTensorInertAdicCompletionStatement
import Definitions.hex_5b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMemIntegralUnitaryDoubleCosetOfGLnDoubleCStatement
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertDoubleCoset
open Formalism.UG
open scoped Matrix
open IsDedekindDomain NumberField
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
  {σ : v.adicCompletion K →+* v.adicCompletion K} {n : ℕ}

theorem GlobalTheory.InertDoubleCoset.same_dc {π π' : v.adicCompletion K} (hπ : π ≠ 0) (hv : Valued.v π' = Valued.v π) (d : Fin n → ℤ)
    {g g' : GL (Fin n) (v.adicCompletion K)}
    (hg : ∃ k₁ ∈ GLint (Fin n) (Ov K v), ∃ k₂ ∈ GLint (Fin n) (Ov K v),
      g.1 = k₁.1 * Matrix.diagonal (fun i => π ^ d i) * k₂.1)
    (hg' : ∃ k₁ ∈ GLint (Fin n) (Ov K v), ∃ k₂ ∈ GLint (Fin n) (Ov K v),
      g'.1 = k₁.1 * Matrix.diagonal (fun i => π' ^ d i) * k₂.1) :
    ∃ h ∈ GLint (Fin n) (Ov K v), ∃ k ∈ GLint (Fin n) (Ov K v), g' = h * g * k := by sorry
