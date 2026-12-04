-- Prove2me | Theorems.hex_0e.hex_2d.Thm_GlobalTheory_T_isCMPairingFamily_of_polarisationDiagonal_complex
-- name    : GlobalTheory.T.isCMPairingFamily_of_polarisationDiagonal_complex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:48:57.303151+00:00
-- url     : https://prove2.me/theorems/0e2dd9a1-bf1d-5b8e-ae78-ddd041b5bd72
-- title:
--   T: is CMPairing Family of polarisation Diagonal complex
-- statement:
--   The T construction uses the is CMPairing Family of polarisation Diagonal complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/IsCMPairingFamilyOfPolarisationDiagonalComplexStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/IsCMPairingFamilyOfPolarisationDiagonalComplexStatement.lean#L10-L11

import Mathlib
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsCMPairingFamilyOfPolarisationDiagonalComplex
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_59.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsCMPairingFamilyOfPolarisationDiagonalComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCMPairingFamily_of_polarisationDiagonal_complex : ThetaUnifAV → Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (ω : ℂ) (C : Ell H ℂ ω) (D : Datum H) (ε : ℤˣ) (h : D.La → D.La → OK H) (T : PAT H (Sp ℂ)) (L : Submodule (𝓞 E) D.La) (ψ : L → (C.P.A ⟶ T.t.G)), IsKForm D ε h → (∀ x ∈ L, x ≠ 0 → 0 < (ε : ℤ) * D.EF (H.w0 • x) x) → PureType.IsHomFamily T.t C.P.A C.P.L C.v L (2 * ω - 1) Set.univ ψ → IsFam C T h L ψ := by sorry
