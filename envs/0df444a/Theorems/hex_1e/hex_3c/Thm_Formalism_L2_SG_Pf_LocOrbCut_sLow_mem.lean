-- Prove2me | Theorems.hex_1e.hex_3c.Thm_Formalism_L2_SG_Pf_LocOrbCut_sLow_mem
-- name    : Formalism.L2.SG.Pf.LocOrbCut.sLow_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:47:36.474046+00:00
-- url     : https://prove2.me/theorems/1e3c0cca-0a2a-5bb2-9cbb-13d63e2023fd
-- title:
--   Loc Orb Cut: s Low mem
-- statement:
--   The Loc Orb Cut construction uses the s Low mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbVal.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbVal.lean#L40-L46

import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Definitions.hex_32.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbVal
import Theorems.hex_24.hex_f8.Thm_Formalism_DoubleCosetMeasures_P_sLow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open MeasureTheory Formalism.MainNotions.S Formalism.L2.SG.Pf.LocOrbSumPf
open Classical
variable {K : Type} [CommRing K]

theorem Formalism.L2.SG.Pf.LocOrbCut.sLow_mem (R : Subring K) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : ∀ i j, A i j ∈ R) :
    Formalism.DoubleCosetMeasures.sLow A ∈ R := by sorry
