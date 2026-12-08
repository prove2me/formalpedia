-- Prove2me | Theorems.hex_18.hex_b7.Thm_GlobalTheory_CompanionTheory_Jp_rank_residue_map_le_rank_fraction_map
-- name    : GlobalTheory.CompanionTheory.Jp.rank_residue_map_le_rank_fraction_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:28:28.35575+00:00
-- url     : https://prove2.me/theorems/18b7e6a3-7ee3-5d0f-8223-c54aa0be6518
-- title:
--   Jp: rank residue map le rank fraction map
-- statement:
--   The Jp construction uses the rank residue map le rank fraction map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankResidueLeRankGeneric.lean#L7-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankResidueLeRankGeneric.lean#L7-L34

import Mathlib
import Definitions.hex_72.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroMinorOfRank
import Definitions.hex_aa.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KvFintype
import Definitions.hex_51.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankResidueLeRankGeneric
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp

theorem GlobalTheory.CompanionTheory.Jp.rank_residue_map_le_rank_fraction_map :
    ∀ (O L : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [Field L] [Algebra O L]
      [IsFractionRing O L] (n : ℕ) (T : Matrix (Fin n) (Fin n) O),
      (T.map (IsLocalRing.residue O)).rank ≤ (T.map (algebraMap O L)).rank := by sorry
