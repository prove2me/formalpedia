-- Prove2me | Theorems.hex_01.hex_53.Thm_GlobalTheory_ZH_RealModel_lab_wt_eq
-- name    : GlobalTheory.ZH.RealModel.lab_wt_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:15:46.123132+00:00
-- url     : https://prove2.me/theorems/0153c633-9bb3-5143-8563-b0ace9bb8c89
-- title:
--   Real Model: lab wt eq
-- statement:
--   The Real Model construction uses the lab wt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/LabKerUnique.lean#L339-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/LabKerUnique.lean#L339-L342

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_f7.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LabKerUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out Classical
open GlobalTheory.ZH.RealModel
open Inh
variable (B : Scheme.{0})
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {S : ThetaSys o Ω} (ρ : S.Real)
variable {ρ} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}

theorem GlobalTheory.ZH.RealModel.lab_wt_eq (l : u.Lab) (α : u.D.toPre.X) : ∃ x : S.Gam, ∀ t : S.perp l.yy.ker,
    l.wt α t = ZMod.castHom (dvd_mul_left S.N S.r) (ZMod S.N) (eStd S.g _ t x) := by sorry
