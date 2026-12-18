-- Prove2me | Theorems.hex_2d.hex_84.Thm_GlobalTheory_UPoinc_UDeepP_exists_fg_over
-- name    : GlobalTheory.UPoinc.UDeepP.exists_fg_over
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:55:22.123796+00:00
-- url     : https://prove2.me/theorems/2d8457ad-ee4f-55fc-9dec-011eedfda9c7
-- title:
--   UDeep P: exists fg over
-- statement:
--   The UDeep P construction uses the exists fg over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuliPointCompCompactificationStructure.lean#L81-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuliPointCompCompactificationStructure.lean#L81-L103

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_99.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUdeep
import Definitions.hex_05.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSysUOver
import Definitions.hex_fe.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProperSemiAbelianFamily
import Definitions.hex_d1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProjOverModel
import Definitions.hex_c6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliPointCompCompactificationStructure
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
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.UDeepP
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {cf : Coeff l} {C : UCompact Xo cf}

theorem GlobalTheory.UPoinc.UDeepP.exists_fg_over {o₂ o₃ Ω : Type} [CommRing o₂] [CommRing o₃] [Field Ω] [Algebra o₂ Ω] [Algebra o₃ Ω]
    (h₂ : Algebra.FiniteType ℤ o₂) (R : Subalgebra o₂ Ω) (hR : R.FG) :
    ∃ R₃ : Subalgebra o₃ Ω, R₃.FG ∧ ∀ x ∈ R, x ∈ R₃ := by sorry
