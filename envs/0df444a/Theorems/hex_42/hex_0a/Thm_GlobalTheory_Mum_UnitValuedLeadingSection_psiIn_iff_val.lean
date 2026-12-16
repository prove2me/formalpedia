-- Prove2me | Theorems.hex_42.hex_0a.Thm_GlobalTheory_Mum_UnitValuedLeadingSection_psiIn_iff_val
-- name    : GlobalTheory.Mum.UnitValuedLeadingSection.psiIn_iff_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:42:47.158815+00:00
-- url     : https://prove2.me/theorems/420a45ba-8a27-5941-b365-bf176e9900ea
-- title:
--   Unit Valued Leading Section: psi In iff val
-- statement:
--   The Unit Valued Leading Section construction uses the psi In iff val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GsJKToOpenTop.lean#L31-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GsJKToOpenTop.lean#L31-L71

import Mathlib
import Definitions.hex_47.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValSectionUnit
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_b5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GsJKToOpenTop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.E8Ring
open GlobalTheory.Mum.UnitValuedLeadingSection
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.UnitValuedLeadingSection
open Formalism.L2.Pj GlobalTheory.PsiCoordLocal

theorem GlobalTheory.Mum.UnitValuedLeadingSection.psiIn_iff_val : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (D : DegPre R) (z : (TK R).left) (J : ((TK R).left ⟶ D.P.A.left) → D.P.L.ι), TopGood D.P z J → ∀ (χ : D.X) (I : Ideal R), D.PsiIn χ I ↔ ∃ r ∈ I, ((val (D.psi χ) (𝟙 _) z J : ((TK R).left.presheaf.stalk z)ˣ) : (TK R).left.presheaf.stalk z) = thK R z (algebraMap R (FractionRing R) r) := by sorry
