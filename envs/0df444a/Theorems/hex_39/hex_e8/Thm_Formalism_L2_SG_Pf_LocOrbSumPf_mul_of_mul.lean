-- Prove2me | Theorems.hex_39.hex_e8.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_mul_of_mul
-- name    : Formalism.L2.SG.Pf.LocOrbSumPf.mul_of_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:16:17.181395+00:00
-- url     : https://prove2.me/theorems/39e80f1e-4e60-5445-9afc-83f9da350631
-- title:
--   Loc Orb Sum Pf: mul of mul
-- statement:
--   The Loc Orb Sum Pf construction uses the mul of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L60-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L60-L80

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

theorem Formalism.L2.SG.Pf.LocOrbSumPf.mul_of_mul {R : Type} [CommRing R] {n : ℕ} (l ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (s : R)
    (hl : ∀ i, l i (Fin.last n) = if i = Fin.last n then 1 else 0)
    (hρ : ∀ j, ρ (Fin.last n) j = if j = Fin.last n then 1 else 0) :
    l * (Matrix.of fun a b => if a = Fin.last n ∧ b = Fin.last n then s else 0) * ρ =
      Matrix.of fun a b => if a = Fin.last n ∧ b = Fin.last n then s else 0 := by sorry
