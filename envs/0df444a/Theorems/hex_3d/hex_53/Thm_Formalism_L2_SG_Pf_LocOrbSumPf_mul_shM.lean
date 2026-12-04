-- Prove2me | Theorems.hex_3d.hex_53.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_mul_shM
-- name    : Formalism.L2.SG.Pf.LocOrbSumPf.mul_shM
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:14:19.715907+00:00
-- url     : https://prove2.me/theorems/3d53d4a8-99f6-5769-b0aa-ecbb9b9b6715
-- title:
--   Loc Orb Sum Pf: mul sh M
-- statement:
--   The Loc Orb Sum Pf construction uses the mul sh M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L114-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L114-L118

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

theorem Formalism.L2.SG.Pf.LocOrbSumPf.mul_shM {δ : ∀ p : PlF D, (D.s.atP p).Fp} {T T' : ℕ} {p : PlF D} {w : Point D.host.E (D.R.rS + 1)}
    (l ρ : MatP D p) (hl : ∀ i, l i (Fin.last D.R.rS) = if i = Fin.last D.R.rS then 1 else 0)
    (hρ : ∀ j, ρ (Fin.last D.R.rS) j = if j = Fin.last D.R.rS then 1 else 0) :
    l * shM δ T T' p w * ρ = shM δ T T' p w := by sorry
