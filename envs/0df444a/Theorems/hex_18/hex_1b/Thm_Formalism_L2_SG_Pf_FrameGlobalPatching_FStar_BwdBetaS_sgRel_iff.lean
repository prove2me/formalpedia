-- Prove2me | Theorems.hex_18.hex_1b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_sgRel_iff
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS.sgRel_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:18:34.04037+00:00
-- url     : https://prove2.me/theorems/181bf538-b066-5a69-b2c2-55e5e871e6f9
-- title:
--   Bwd Beta S: sg Rel iff
-- statement:
--   The Bwd Beta S construction uses the sg Rel iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdBetaS.lean#L103-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdBetaS.lean#L103-L130

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Definitions.hex_d7.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGlob
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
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
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
open OmP
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS.sgRel_iff {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z)
    (hli : LinearIndependent E (Sum.elim F.fl.fvec F'.fl.fvec)) {Ω Ω' : S.V} {ρ σ : E}
    (hΩ : Ω - ρ • F'.fl.z ∈ F'.fl.X) (hΩ' : Ω' - σ • F.fl.z ∈ F.fl.X) {x x' : S.V} (hx : x ∈ F.fl.X)
    (hx' : x' ∈ F'.fl.X) (a a' α α' : E) :
    SgRel F F' (x + a • (F.fl.z + T • Ω)) (x' + a' • (F'.fl.z + T' • Ω')) α α' ↔
      α = a - a' * T' * σ ∧ α' = a * T * ρ - a' := by sorry
