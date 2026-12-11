-- Prove2me | Theorems.hex_38.hex_fb.Thm_GlobalTheory_RayEv_CocRatio_gs_spMap
-- name    : GlobalTheory.RayEv.CocRatio.gs_spMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:44:49.173708+00:00
-- url     : https://prove2.me/theorems/38fb1889-7db8-5060-bd1c-30011de60f7c
-- title:
--   Coc Ratio: gs sp Map
-- statement:
--   The Coc Ratio construction uses the gs sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HorizontalFrameThetaRelation.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HorizontalFrameThetaRelation.lean#L27-L34

import Mathlib
import Definitions.hex_01.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrRatio
import Definitions.hex_5f.hex_04.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqPf
import Definitions.hex_07.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalFrameThetaRelation
import Theorems.hex_23.hex_7f.Thm_GlobalTheory_FrameMove_gs_spMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RayEv
open GlobalTheory GlobalTheory.RayEv GlobalTheory.RayEv.CocRatio
open Formalism.MainNotions.ModuliIntegralCharts.H1

theorem GlobalTheory.RayEv.CocRatio.gs_spMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : Sp B) (a : A) :
    gs (spMap f) y ⊤ (toΓ A a) = gs (𝟙 (Sp B)) y ⊤ (toΓ B (f a)) := by sorry
