-- Prove2me | Theorems.hex_0d.hex_85.Thm_GlobalTheory_MonoHom_pform_apply
-- name    : GlobalTheory.MonoHom.pform_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T17:20:18.252101+00:00
-- url     : https://prove2.me/theorems/0d857531-80f5-5d70-a47b-39097e85da10
-- title:
--   Mono Hom: pform apply
-- statement:
--   The Mono Hom construction uses the pform apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMonoHom.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMonoHom.lean#L14-L16

import Mathlib
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermIdeal
import Definitions.hex_d6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonoHom
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ConeMono
noncomputable section
open GlobalTheory GlobalTheory.MonoHom
variable {X : Type} [AddCommGroup X] {K : Type} [Field K]

theorem GlobalTheory.MonoHom.pform_apply {ι : Type} (e : Module.Basis ι ℤ X) (i j : ι) (x y : X) :
    pform e i j x y = e.coord i x * e.coord j y := by sorry
