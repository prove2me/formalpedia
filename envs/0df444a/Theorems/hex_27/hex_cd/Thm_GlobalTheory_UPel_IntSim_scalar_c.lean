-- Prove2me | Theorems.hex_27.hex_cd.Thm_GlobalTheory_UPel_IntSim_scalar_c
-- name    : GlobalTheory.UPel.IntSim.scalar_c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:31.698724+00:00
-- url     : https://prove2.me/theorems/27cd93f2-ed81-5c4b-b672-853fccbe2372
-- title:
--   Int Sim: scalar c
-- statement:
--   The Int Sim construction uses the scalar c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeRel.lean#L78-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeRel.lean#L78-L78

import Mathlib
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_ac.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open GlobalTheory.UPel.IntSim
variable {D : Datum F} {p : ℕ}

theorem GlobalTheory.UPel.IntSim.scalar_c (D : Datum F) (m : ℕ) (hm : m.Coprime p) : (scalar D m hm).c = m ^ 2 := by sorry
