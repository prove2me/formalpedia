-- Prove2me | Theorems.hex_08.hex_f1.Thm_P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_omp_f__b01f5c8b4191
-- name    : P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_omp_f__b01f5c8b4191
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:12:07.37969+00:00
-- url     : https://prove2.me/theorems/08f11ee1-8d35-5962-b63c-e3b5e773703d
-- title:
--   P2 M Formalism L2 SG NGCut Normal Vector Pairings br S omp f  b01f5c8b4191: P2 M Formalism L2 SG NGCut Normal Vector Pairings br S omp f  b01f5c8b4191
-- statement:
--   The P2 M Formalism L2 SG NGCut Normal Vector Pairings br S omp f  b01f5c8b4191 construction uses the P2 M Formalism L2 SG NGCut Normal Vector Pairings br S omp f  b01f5c8b4191 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PairingOmegaPrimeZ.lean#L93-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PairingOmegaPrimeZ.lean#L93-L100

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_9e.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairingOmegaPrimeZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
open Formalism.MainNotions.S Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable (F : FlagG S r T) (F' : FlagG S r T')

theorem P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_omp_f__b01f5c8b4191 (b : Fin (r + 1)) :
    brS S (omp F F') (F'.fvec b) = if b = Fin.last r then (Zhat F F').adjugate (Fin.last r) (Fin.last r) * -T' else 0 := by sorry

alias «Formalism».«L2».«SG».«NGCut».«NormalVectorPairings».«brS_omp_f'» := P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_omp_f__b01f5c8b4191
