-- Prove2me | Theorems.hex_02.hex_63.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_fL_hasSum
-- name    : Formalism.L2.SG.Pf.LocOrbSumPf.fL_hasSum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:41:55.665482+00:00
-- url     : https://prove2.me/theorems/0263c628-3c91-5a0e-80ef-a30acb58ec9c
-- title:
--   Loc Orb Sum Pf: f L has Sum
-- statement:
--   The Loc Orb Sum Pf construction uses the f L has Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L170-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L170-L286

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

theorem Formalism.L2.SG.Pf.LocOrbSumPf.fL_hasSum (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (T T' : ℕ) (p : PlF D) (w : Point D.host.E (D.R.rS + 1)) (hS : ModShift δ T T' p w)
    (hO : ∀ (a : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1)) (c : (M p).Cls D.R.rS), OrbCut (M p) a c)
    (τ : Option ((M p).Cls D.R.rS)) :
    HasSum (fL M δ T T' p w τ) (BBtop M δ T T' p w τ) ∧ Summable (fun O => ‖fL M δ T T' p w τ O‖) := by sorry
