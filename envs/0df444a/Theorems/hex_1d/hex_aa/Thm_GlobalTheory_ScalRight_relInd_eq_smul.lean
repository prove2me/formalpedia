-- Prove2me | Theorems.hex_1d.hex_aa.Thm_GlobalTheory_ScalRight_relInd_eq_smul
-- name    : GlobalTheory.ScalRight.relInd_eq_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:36:42.791384+00:00
-- url     : https://prove2.me/theorems/1daa7163-c925-5884-872c-6b2cad77ac5f
-- title:
--   Scal Right: rel Ind eq smul
-- statement:
--   The Scal Right construction uses the rel Ind eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialRight.lean#L45-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialRight.lean#L45-L54

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_6b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.ScalRight
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α β : Type} [Fintype α] [Fintype β] [LinearOrder β]
  {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {c : α → β → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
  {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.ScalRight.relInd_eq_smul (f : ∀ i, (Σ j, c i j) ≃ m i) (σ : Representation ℂ (∀ i, Levi k (c i)) W)
    (z : Levi k m) (hz : z ∈ relParab k f) (hc : ∀ x, x * z = z * x) (a : ℂ)
    (ha : ((relDeltaHalf k c (relProj k f ⟨z, hz⟩) : ℂˣ) : ℂ) • σ (relProj k f ⟨z, hz⟩) = a • LinearMap.id) :
    relInd f σ z = a • LinearMap.id := by sorry
