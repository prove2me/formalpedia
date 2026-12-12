-- Prove2me | Theorems.hex_23.hex_f2.Thm_GlobalTheory_MumFam_FactorAdj_c_xp
-- name    : GlobalTheory.MumFam.FactorAdj.c_xp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:07:38.802194+00:00
-- url     : https://prove2.me/theorems/23f2669f-8a6d-5f3a-a476-478adc48febc
-- title:
--   Factor Adj: c xp
-- statement:
--   The Factor Adj construction uses the c xp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CFxi.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CFxi.lean#L16-L21

import Mathlib
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
import Definitions.hex_0c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CFxi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam
noncomputable section
open GlobalTheory GlobalTheory.MumFam GlobalTheory.MumFam.FactorAdj
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R}

theorem GlobalTheory.MumFam.FactorAdj.c_xp (F : Factor D D') (y : D'.X) : D.c (F.xp y) = D'.c y ≫ F.pr := by sorry
