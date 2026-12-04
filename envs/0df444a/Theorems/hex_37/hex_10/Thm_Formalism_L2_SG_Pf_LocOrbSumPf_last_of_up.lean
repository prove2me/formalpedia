-- Prove2me | Theorems.hex_37.hex_10.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_last_of_up
-- name    : Formalism.L2.SG.Pf.LocOrbSumPf.last_of_up
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:14:21.383848+00:00
-- url     : https://prove2.me/theorems/3710840e-86d3-5d7e-a5fc-53f06c65f7ba
-- title:
--   Loc Orb Sum Pf: last of up
-- statement:
--   The Loc Orb Sum Pf construction uses the last of up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L89-L94

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbSumPf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.LocOrbSumPf.last_of_up {R : Type} [CommRing R] {n : ℕ} (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h1 : ∀ a, ρ a a = 1) (h2 : ∀ a b, b < a → ρ a b = 0) (j : Fin (n + 1)) :
    ρ (Fin.last n) j = if j = Fin.last n then 1 else 0 := by sorry
