-- Prove2me | Theorems.hex_38.hex_b2.Thm_GlobalTheory_UPoinc_exists_linearEquiv_labelled_of_uIsLabW
-- name    : GlobalTheory.UPoinc.exists_linearEquiv_labelled_of_uIsLabW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:36:33.370398+00:00
-- url     : https://prove2.me/theorems/38b2fc72-c19c-5ff6-a071-1d9523b74713
-- title:
--   UPoinc: exists linear Equiv labelled of u Is Lab W
-- statement:
--   The UPoinc construction uses the exists linear Equiv labelled of u Is Lab W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearEquivLabelledLatticesUnitaryTraits.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearEquivLabelledLatticesUnitaryTraits.lean#L15-L23

import Mathlib
import Definitions.hex_f8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelledUnitaryTraitsLatticesEquivConnectedFibreStatement
import Definitions.hex_0f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZhModelProperOverUSetup
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_54.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearEquivLabelledLatticesUnitaryTraits
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open Classical

theorem GlobalTheory.UPoinc.exists_linearEquiv_labelled_of_uIsLabW : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H), 1 ≤ Dw.p + Dw.q → ∀ (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (cf : Coeff l) (C : UCompact Xo cf), ∀ (X : USetup C) (wi : UWit X), IsProjOver X.M.s → ∀ (p : ℕ) [Fact p.Prime] (z : X.M.Z) (ct ct' : UCTrait X p z) (yy : X.S.Gam →+ ModN (X.S.r * X.S.N) ct.T.P.D.toPre.X) (yy' : X.S.Gam →+ ModN (X.S.r * X.S.N) ct'.T.P.D.toPre.X), UIsLabW X wi ct yy → UIsLabW X wi ct' yy' → ∃ e : ct.T.P.D.toPre.X ≃ₗ[𝓞 E] ct'.T.P.D.toPre.X, ∀ a μ, yy a = QuotientAddGroup.mk μ → yy' a = QuotientAddGroup.mk (e μ) := by sorry
