-- Prove2me | Theorems.hex_19.hex_c7.Thm_Formalism_L2_Col_ocbT_red_symm
-- name    : Formalism.L2.Col.ocbT_red_symm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:58:11.744335+00:00
-- url     : https://prove2.me/theorems/19c737c1-5f31-51ab-a469-e8ae6172a676
-- title:
--   Col: ocb T red symm
-- statement:
--   The Col construction uses the ocb T red symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/OcbTIntOfStab.lean#L82-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/OcbTIntOfStab.lean#L82-L122

import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ocbT_red_symm (hq0 : (q : E) ≠ 0) {n c : ℕ} {h₀ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hh₀ : h₀ ∈ stabL E (n + c) (LocE.lamY P q n c (fun i => i + 1)))
    {hbar : (Fin (n + c) → 𝓞 E ⧸ P.asIdeal) ≃ₗ[𝓞 E ⧸ P.asIdeal] (Fin (n + c) → 𝓞 E ⧸ P.asIdeal)}
    (hred₀ : ocbIsRed P q n c h₀ hbar) {l s : ℕ} (hl : l < n + c) (hs : s < n + c) :
    Loc.atN (hbar.symm (Loc.eN _ (n + c) s)) l = redP P (ocbBEnt n n q h₀.symm.toLinearMap l s) := by sorry
