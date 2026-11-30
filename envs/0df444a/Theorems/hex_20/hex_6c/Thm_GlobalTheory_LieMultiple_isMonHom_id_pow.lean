-- Prove2me | Theorems.hex_20.hex_6c.Thm_GlobalTheory_LieMultiple_isMonHom_id_pow
-- name    : GlobalTheory.LieMultiple.isMonHom_id_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:46:14.810802+00:00
-- url     : https://prove2.me/theorems/206cb04d-2f82-4cef-a79a-c6743ca8edfc
-- title:
--   Lie Multiple: is Mon Hom id pow
-- statement:
--   The Lie Multiple construction uses the is Mon Hom id pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/QuadraticEquationOfDerivative.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/QuadraticEquationOfDerivative.lean#L28-L35

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieCombOneIffComp
import Definitions.hex_86.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CurveHomExtOfDerivativeLieBasisStatement
import Definitions.hex_b0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_QuadraticEquationOfDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory GlobalTheory.LieMultiple
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]

theorem GlobalTheory.LieMultiple.isMonHom_id_pow [IsCommMonObj G] (n : ℕ) : IsMonHom ((𝟙 G) ^ n) := by sorry
