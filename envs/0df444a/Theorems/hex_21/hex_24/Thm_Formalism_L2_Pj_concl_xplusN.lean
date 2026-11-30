-- Prove2me | Theorems.hex_21.hex_24.Thm_Formalism_L2_Pj_concl_xplusN
-- name    : Formalism.L2.Pj.concl_xplusN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:44:25.67416+00:00
-- url     : https://prove2.me/theorems/21243c17-3aa3-5993-89b1-969c4ac41f1c
-- title:
--   Pj: concl xplus N
-- statement:
--   The Pj construction uses the concl xplus N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ExtendedPointBaseChange.lean#L148-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ExtendedPointBaseChange.lean#L148-L151

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (N : ∀ j ka, (B.KO →+* ℂ) → B.Cusp j ka → ℝ)
    (h0 : ∀ j ka σ F, 0 ≤ N j ka σ F) (h1 : ∀ j ka σ F, N j ka σ F = 0 ↔ F = 0)
    (h2 : ∀ j ka σ (a : B.KO) F, N j ka σ (a • F) = ‖σ a‖ * N j ka σ F)
    (h3 : ∀ j ka σ F G, N j ka σ (F + G) ≤ N j ka σ F + N j ka σ G)
    (h4 : ∀ j ka σ F, N j ka σ F ≤ B.supN j ka σ F)
set_option maxHeartbeats 4000000

theorem Formalism.L2.Pj.concl_xplusN (X : PJ D B P j) (E : PtExt X) (hM : IntAtExt X E) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j)
    (T : ℕ) (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ) (β : ℝ) :
    Concl (xplusN N h0 h1 h2 h3 h4 X E hM) (scalarsWithNorm N h0 h1 h2 h3 h4 S) ka wL wF T nus β ↔
      Concl X S ka wL wF T nus β := by sorry
