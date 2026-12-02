-- Prove2me | Theorems.hex_3f.hex_3e.Thm_P2M_Formalism_L2_SG_Pf_NcS_IntWittAlg_mul_mem__136e8c63ae5c
-- name    : P2M_Formalism_L2_SG_Pf_NcS_IntWittAlg_mul_mem__136e8c63ae5c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:12:03.413185+00:00
-- url     : https://prove2.me/theorems/3f3eeeb2-6b9d-5098-bf4a-3bbca3097d5d
-- title:
--   P2 M Formalism L2 SG Pf Nc S Int Witt Alg mul mem  136e8c63ae5c: P2 M Formalism L2 SG Pf Nc S Int Witt Alg mul mem  136e8c63ae5c
-- statement:
--   The P2 M Formalism L2 SG Pf Nc S Int Witt Alg mul mem  136e8c63ae5c construction uses the P2 M Formalism L2 SG Pf Nc S Int Witt Alg mul mem  136e8c63ae5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSIntWittAlg.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSIntWittAlg.lean#L137-L140

import Mathlib
import Definitions.hex_34.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSIntWittSt
import Definitions.hex_29.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSIntWittAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.IntWittAlg
open Matrix Formalism.UG
variable {S : Type} [CommRing S] (O : Subring S)

theorem P2M_Formalism_L2_SG_Pf_NcS_IntWittAlg_mul_mem__136e8c63ae5c {n : ℕ} (M N : Matrix (Fin n) (Fin n) S) (hM : ∀ i j, M i j ∈ O) (hN : ∀ i j, N i j ∈ O)
    (i j : Fin n) : (M * N) i j ∈ O := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcS».«IntWittAlg».«mul_mem'» := P2M_Formalism_L2_SG_Pf_NcS_IntWittAlg_mul_mem__136e8c63ae5c
