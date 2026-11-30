-- Prove2me | Theorems.hex_19.hex_0b.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_piRep_apply
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.piRep_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:11:29.802415+00:00
-- url     : https://prove2.me/theorems/190b4be9-7490-435f-97fd-d77cb994c2d7
-- title:
--   Annihilator Quotient Finite: pi Rep apply
-- statement:
--   The Annihilator Quotient Finite construction uses the pi Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/TopLeCopiesSelf.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/TopLeCopiesSelf.lean#L33-L34

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_1e.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_TopLeCopiesSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
variable {k G V N : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup N] [Module k N]

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.piRep_apply (ρ : Representation k G V) (ι : Type) (g : G) (F : ι → V) (i : ι) :
    piRep ρ ι g F i = ρ g (F i) := by sorry

attribute [defeq] UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.piRep_apply
