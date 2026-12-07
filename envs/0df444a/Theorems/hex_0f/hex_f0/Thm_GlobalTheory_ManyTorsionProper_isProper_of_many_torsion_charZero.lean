-- Prove2me | Theorems.hex_0f.hex_f0.Thm_GlobalTheory_ManyTorsionProper_isProper_of_many_torsion_charZero
-- name    : GlobalTheory.ManyTorsionProper.isProper_of_many_torsion_charZero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:53:15.625275+00:00
-- url     : https://prove2.me/theorems/0ff0e6df-c2f8-5ed5-9cb5-4d19d0d64105
-- title:
--   Many Torsion Proper: is Proper of many torsion char Zero
-- statement:
--   The Many Torsion Proper construction uses the is Proper of many torsion char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperOfManyTorsionPointsCharZero.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperOfManyTorsionPointsCharZero.lean#L17-L30

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_6c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfSmConnOfIsProperStatement
import Definitions.hex_5e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperSmoothConnGroupOfManyTorsionCharPStatement
import Definitions.hex_68.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismOpenAffineLineAbelianSchemeConstStatement
import Definitions.hex_7f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonconstantRationalCurveNonproperGroupStatement
import Definitions.hex_9f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharPSpecialisationSmoothCommGroupCurveStatement
import Definitions.hex_af.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperOfManyTorsionPointsCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ManyTorsionProper

theorem GlobalTheory.ManyTorsionProper.isProper_of_many_torsion_charZero : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (G : Over (Sp k)) [GrpObj G], GlobalTheory.SS.SmConn G → ∀ g : ℕ, SmoothOfRelativeDimension g G.hom → ∀ m : ℕ, ∀ s : Finset (𝟙_ (Over (Sp k)) ⟶ G), (∀ x ∈ s, x ^ m = 1) → m ^ (2 * g) < m * s.card → IsProper G.hom := by sorry
