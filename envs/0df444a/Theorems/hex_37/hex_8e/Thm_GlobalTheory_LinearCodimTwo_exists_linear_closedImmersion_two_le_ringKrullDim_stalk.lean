-- Prove2me | Theorems.hex_37.hex_8e.Thm_GlobalTheory_LinearCodimTwo_exists_linear_closedImmersion_two_le_ringKrullDim_stalk
-- name    : GlobalTheory.LinearCodimTwo.exists_linear_closedImmersion_two_le_ringKrullDim_stalk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:59.207563+00:00
-- url     : https://prove2.me/theorems/378ef8bb-f246-5b13-ac2b-26c3d1469caa
-- title:
--   Linear Codim Two: exists linear closed Immersion two le ring Krull Dim stalk
-- statement:
--   The Linear Codim Two construction uses the exists linear closed Immersion two le ring Krull Dim stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearClosedImmersionProjectiveSpaceCodimT.lean#L15-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearClosedImmersionProjectiveSpaceCodimT.lean#L15-L60

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_f7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearClosedImmersionProjectiveSpaceCodimT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.LinearCodimTwo
open GlobalTheory.ProjSpace GlobalTheory.Adelic

theorem GlobalTheory.LinearCodimTwo.exists_linear_closedImmersion_two_le_ringKrullDim_stalk :
    ∀ (F : Type) [Field F] (N : ℕ), ∃ ℓ : PSpace F N ⟶ PSpace F (N + 2), IsClosedImmersion ℓ ∧
      ℓ ≫ PSpace.str F (N + 2) = PSpace.str F N ∧
      ∀ y, 2 ≤ ringKrullDim ((PSpace F (N + 2)).presheaf.stalk (ℓ y)) := by sorry
