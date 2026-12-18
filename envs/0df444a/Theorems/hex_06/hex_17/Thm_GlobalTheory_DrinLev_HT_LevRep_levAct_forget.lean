-- Prove2me | Theorems.hex_06.hex_17.Thm_GlobalTheory_DrinLev_HT_LevRep_levAct_forget
-- name    : GlobalTheory.DrinLev.HT.LevRep.levAct_forget
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T07:26:20.124267+00:00
-- url     : https://prove2.me/theorems/0617cd24-21fd-524d-b8c4-1b6470e9bb0c
-- title:
--   Lev Rep: lev Act forget
-- statement:
--   The Lev Rep construction uses the lev Act forget property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsHeckeMapLevRefl.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsHeckeMapLevRefl.lean#L87-L92

import Mathlib
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRankOneIdem
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_7f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsFullSetCompEquiv
import Definitions.hex_81.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForgetIsHeckeOne
import Definitions.hex_c0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtModelForgetFiniteEtale
import Definitions.hex_1c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsHeckeMapLevRefl
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory GlobalTheory.AV GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo
open GlobalTheory GlobalTheory.DrinLev GlobalTheory.DrinLev.HT
open GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R}
open GlobalTheory.DrinLev.HT.LevRep
variable {N : ℕ} {w : Ideal (𝓞 D.F)} {m : ℕ} {e : D.O}
variable (M : LevRep b N w m e)

theorem GlobalTheory.DrinLev.HT.LevRep.levAct_forget (F₀ : RepFam b N) (g : GL (Fin D.n) (𝓞 D.F ⧸ w ^ m)) :
    M.levAct g ≫ M.forget F₀ = M.forget F₀ := by sorry
