-- Prove2me | Theorems.hex_41.hex_a4.Thm_PI_TCS_gsmem
-- name    : PI.TCS.gsmem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:49:58.723696+00:00
-- url     : https://prove2.me/theorems/41a44c31-bac2-5ed3-83d7-8072a5f97800
-- title:
--   TCS: gsmem
-- statement:
--   The TCS construction uses the gsmem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/FrameMemLocP.lean#L123-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/FrameMemLocP.lean#L123-L134

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.TCS.gsmem {p : Ideal (𝓞 E)} [hp : p.IsPrime] {G : 𝓞 E} {Λ : Submodule (𝓞 E) S.V} {d : E} {v : S.V}
    {s w : 𝓞 E} (hs : s ∉ p) (hd : (s : E) * d = (G : E) * w) (hv : v ∈ Formalism.HermitianLatticesTheory.localization₂ p Λ) :
    d • v ∈ Formalism.HermitianLatticesTheory.localization₂ p (Ideal.span {G} • Λ) := by sorry
