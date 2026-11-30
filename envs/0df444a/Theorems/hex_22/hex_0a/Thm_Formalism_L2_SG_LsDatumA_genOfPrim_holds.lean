-- Prove2me | Theorems.hex_22.hex_0a.Thm_Formalism_L2_SG_LsDatumA_genOfPrim_holds
-- name    : Formalism.L2.SG.LsDatumA.genOfPrim_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:33:12.324901+00:00
-- url     : https://prove2.me/theorems/220a9d46-49aa-5af2-856f-c5cd8837a6cb
-- title:
--   Ls Datum A: gen Of Prim holds
-- statement:
--   The Ls Datum A construction uses the gen Of Prim holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumAGP.lean#L53-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumAGP.lean#L53-L163

import Mathlib
import Definitions.hex_e8.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocalCountOfGlue
import Definitions.hex_eb.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAGP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem Formalism.L2.SG.LsDatumA.genOfPrim_holds (M : Model F E) (r n : ℕ) : GenOfPrim M r n := by sorry
