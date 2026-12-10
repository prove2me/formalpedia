-- Prove2me | Theorems.hex_16.hex_89.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_isLocBasis_dual
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.isLocBasis_dual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T01:06:56.087033+00:00
-- url     : https://prove2.me/theorems/16890e8a-7fd6-5e9d-9932-0a592c023d5d
-- title:
--   Col Val S: is Loc Basis dual
-- statement:
--   The Col Val S construction uses the is Loc Basis dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ColMemOfIsLocBasis.lean#L82-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ColMemOfIsLocBasis.lean#L82-L129

import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_c4.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_CoefficientMapSurjective
import Definitions.hex_2c.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_ColMemOfIsLocBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (l : ℕ) [hl : Fact l.Prime]

theorem Formalism.L2.GlobalTheoryTheory.ColValS.isLocBasis_dual (σ : K →+* K) (J : Matrix (Fin n) (Fin n) K) {L : Submodule (𝓞 K) (Fin n → K)} (hfg : L.FG)
    {Y : GL (Fin n) K} (hY : Formalism.L2.Forms.IsLocBasis l (L : Set (Fin n → K)) Y) (B0 : GL (Fin n) K)
    (hB0 : ((B0⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = Formalism.UG.cT σ (Y : Matrix (Fin n) (Fin n) K) * J) :
    Formalism.L2.Forms.IsLocBasis l (Formalism.BasicNotions.dualSet σ J L) B0 := by sorry
