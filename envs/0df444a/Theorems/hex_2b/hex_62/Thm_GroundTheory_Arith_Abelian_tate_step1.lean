-- Prove2me | Theorems.hex_2b.hex_62.Thm_GroundTheory_Arith_Abelian_tate_step1
-- name    : GroundTheory.Arith.Abelian.tate_step1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:37:55.747309+00:00
-- url     : https://prove2.me/theorems/2b62c347-8b57-55e1-9fdd-fd89b310be75
-- title:
--   Abelian: tate step1
-- statement:
--   The Abelian construction uses the tate step1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplit.lean#L138-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplit.lean#L138-L179

import Mathlib
import Definitions.hex_dc.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronTate
import Definitions.hex_8e.hex_62.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing IsDiscreteValuationRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [DecidableEq (ResidueField 𝒪)] {π : 𝒪}
  (hπ : Irreducible π) (W : WeierstrassCurve 𝒪)
include hπ

theorem GroundTheory.Arith.Abelian.tate_step1 (W : WeierstrassCurve 𝒪) (hc : ¬π ∣ W.c₄) (h3 : π ∣ W.a₃) (h4 : π ∣ W.a₄)
    (h6 : π ∣ W.a₆) {s₀ : 𝒪} (hs₀ : π ∣ s₀ ^ 2 + W.a₁ * s₀ - W.a₂) :
    ∃ s₁ : 𝒪, ((⟨1, 0, s₁, 0⟩ : VariableChange 𝒪) • W).a₂ = 0 ∧
      IsUnit ((⟨1, 0, s₁, 0⟩ : VariableChange 𝒪) • W).a₁ ∧
      π ∣ ((⟨1, 0, s₁, 0⟩ : VariableChange 𝒪) • W).a₃ ∧
      π ∣ ((⟨1, 0, s₁, 0⟩ : VariableChange 𝒪) • W).a₄ ∧
      π ∣ ((⟨1, 0, s₁, 0⟩ : VariableChange 𝒪) • W).a₆ := by sorry
