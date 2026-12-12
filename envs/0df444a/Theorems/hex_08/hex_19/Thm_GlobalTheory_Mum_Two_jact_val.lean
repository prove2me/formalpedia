-- Prove2me | Theorems.hex_08.hex_19.Thm_GlobalTheory_Mum_Two_jact_val
-- name    : GlobalTheory.Mum.Two.jact_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:19:47.388684+00:00
-- url     : https://prove2.me/theorems/08198ade-a8b9-58e7-8246-a1aaf3507e16
-- title:
--   Two: jact val
-- statement:
--   The Two construction uses the jact val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionMapWelldefinedAdditiveCharacters.lean#L210-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionMapWelldefinedAdditiveCharacters.lean#L210-L213

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_d8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformizationEndomorphismCalculus
import Definitions.hex_45.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionMapWelldefinedAdditiveCharacters
import Theorems.hex_01.hex_d4.Thm_GlobalTheory_ZH_CrdIso_rr
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_ZM_RepBC_rr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Two
variable {R : Type} [CommRing R] [IsDomain R] {D₁ D₂ : DegPre R}
open GlobalTheory.TorusExt
variable {b : D₁.P.A ⟶ D₂.P.A} {hh : D₂.X →+ D₁.X} {F : Type} [Field F] [Algebra (FractionRing R) F]

theorem GlobalTheory.Mum.Two.jact_val {u : ∀ χ, LB.Gen (CmpLB D₁ D₂ b (hh χ) χ)} (hu : ∀ χ, Nrm (u χ)) {g : GtPtF D₁ F}
    {g' : GtPtF D₂ F} (hA : Act D₁ D₂ b hh g g') (χ : D₂.X) {y J} (hJ : Good (JN D₁ D₂) y J) :
    charVal g' χ y (rr J) = charVal g (hh χ) y (rl J) * val (u χ) g.b.left y J := by sorry
