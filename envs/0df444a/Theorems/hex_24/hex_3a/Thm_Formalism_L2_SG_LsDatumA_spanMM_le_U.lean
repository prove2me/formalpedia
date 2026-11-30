-- Prove2me | Theorems.hex_24.hex_3a.Thm_Formalism_L2_SG_LsDatumA_spanMM_le_U
-- name    : Formalism.L2.SG.LsDatumA.spanMM_le_U
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:12:28.210177+00:00
-- url     : https://prove2.me/theorems/243a4155-51c9-41c3-b789-53c334058529
-- title:
--   Ls Datum A: span MM le U
-- statement:
--   The Ls Datum A construction uses the span MM le U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumACR.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumACR.lean#L36-L42

import Mathlib
import Definitions.hex_eb.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAGP
import Definitions.hex_c7.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACR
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
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) {r : ℕ}

theorem Formalism.L2.SG.LsDatumA.spanMM_le_U (t : Term V M r) :
    Submodule.span E (Set.range (H.MMfam t)) ≤ Submodule.span E (Set.range (Sum.elim t.f t.f')) := by sorry
