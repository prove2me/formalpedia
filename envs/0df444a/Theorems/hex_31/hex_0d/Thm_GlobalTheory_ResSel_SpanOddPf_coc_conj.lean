-- Prove2me | Theorems.hex_31.hex_0d.Thm_GlobalTheory_ResSel_SpanOddPf_coc_conj
-- name    : GlobalTheory.ResSel.SpanOddPf.coc_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:38:51.323905+00:00
-- url     : https://prove2.me/theorems/310d44a8-1b4d-516e-a28b-beb32b827fe6
-- title:
--   Span Odd Pf: coc conj
-- statement:
--   The Span Odd Pf construction uses the coc conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleFormsSpanOddResidueChar.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleFormsSpanOddResidueChar.lean#L89-L94

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_cc.hex_27.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_SkolemNoether
import Definitions.hex_6b.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnramifiedNoJump
import Definitions.hex_c0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleFormsSpanOddResidueChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.SpanOddPf
open Matrix
variable {G K : Type} [Group G] [Field K] {r : ℕ}

theorem GlobalTheory.ResSel.SpanOddPf.coc_conj (ρ : G →* Matrix (Fin r) (Fin r) K) (c : G → Fin r → K) (hc : ∀ g h, c (g * h) = c g + ρ g *ᵥ c h)
    (g h : G) (hh : ρ h = 1) : c (g * h * g⁻¹) = ρ g *ᵥ c h := by sorry
