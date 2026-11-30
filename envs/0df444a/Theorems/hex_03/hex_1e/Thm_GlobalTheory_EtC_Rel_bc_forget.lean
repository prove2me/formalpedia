-- Prove2me | Theorems.hex_03.hex_1e.Thm_GlobalTheory_EtC_Rel_bc_forget
-- name    : GlobalTheory.EtC.Rel.bc_forget
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:54:18.991282+00:00
-- url     : https://prove2.me/theorems/031ef5c8-8468-5008-be97-a8251d10f394
-- title:
--   Rel: bc forget
-- statement:
--   The Rel construction uses the bc forget property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsContinuousForgetForget.lean#L46-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsContinuousForgetForget.lean#L46-L46

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsContinuousForgetForget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Rel
variable (X : Scheme.{0})
variable {X} {Y : Scheme.{0}} (f : Y ⟶ X)
set_option backward.isDefEq.respectTransparency.types false

theorem GlobalTheory.EtC.Rel.bc_forget : bc f ⋙ Scheme.Etale.forget Y = Scheme.Etale.forget X ⋙ Over.pullback f := by sorry
