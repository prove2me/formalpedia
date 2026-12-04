-- Prove2me | Theorems.hex_40.hex_c5.Thm_Formalism_L2_SG_Pf_Coef_densTh_of_ga
-- name    : Formalism.L2.SG.Pf.Coef.densTh_of_ga
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:16:29.652639+00:00
-- url     : https://prove2.me/theorems/40c56c17-27c2-5c39-be42-cec0e26866a6
-- title:
--   Coef: dens Th of ga
-- statement:
--   The Coef construction uses the dens Th of ga property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefDensTh.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefDensTh.lean#L9-L12

import Definitions.hex_d2.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DensCongClose
import Definitions.hex_0e.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefDensTh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open Formalism.MainNotions.S.LocalSplitGroups

theorem Formalism.L2.SG.Pf.Coef.densTh_of_ga {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    {δ : ∀ p : PlF D, (D.s.atP p).Fp} {L : Formalism.L2.SG.CntLocal.LocSp D M} {u u' : D.what₂.Word}
    (hG : GaPlusTh M δ u u') : FCount.DensTh M δ L u u' := by sorry
