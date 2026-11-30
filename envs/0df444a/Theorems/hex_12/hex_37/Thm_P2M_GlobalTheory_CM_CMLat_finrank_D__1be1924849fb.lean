-- Prove2me | Theorems.hex_12.hex_37.Thm_P2M_GlobalTheory_CM_CMLat_finrank_D__1be1924849fb
-- name    : P2M_GlobalTheory_CM_CMLat_finrank_D__1be1924849fb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:04:33.420514+00:00
-- url     : https://prove2.me/theorems/12376c09-888d-5d76-add1-338fd9a69721
-- title:
--   P2 M Global Theory CM CMLat finrank D  1be1924849fb: P2 M Global Theory CM CMLat finrank D  1be1924849fb
-- statement:
--   The P2 M Global Theory CM CMLat finrank D  1be1924849fb construction uses the P2 M Global Theory CM CMLat finrank D  1be1924849fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/ExistsIsThetaDegOfIsLocalModel.lean#L123-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/ExistsIsThetaDegOfIsLocalModel.lean#L123-L127

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_e1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsIsKroneckerCharOfDiscr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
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
noncomputable section
open GlobalTheory GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]
open GlobalTheory.CM.CMLat
variable {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} {hP : IsPeriod D ty Pe} {p q : ℕ}

theorem P2M_GlobalTheory_CM_CMLat_finrank_D__1be1924849fb (Z : CMLat hP p q) (b : Bool) : Module.finrank (𝓞 E) (Z.D₁ b).La = 1 := by sorry

alias «GlobalTheory».«CM».«CMLat».«finrank_D₁» := P2M_GlobalTheory_CM_CMLat_finrank_D__1be1924849fb
