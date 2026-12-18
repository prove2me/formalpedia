-- Prove2me | Theorems.hex_47.hex_af.Thm_GlobalTheory_Dieu_wittMap_frobRing_bijective
-- name    : GlobalTheory.Dieu.wittMap_frobRing_bijective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:38:35.627517+00:00
-- url     : https://prove2.me/theorems/47af13f3-f3ef-576f-a103-9891466c5b99
-- title:
--   Dieu: witt Map frob Ring bijective
-- statement:
--   The Dieu construction uses the witt Map frob Ring bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneFrobeniusTwistBijectiveRelFrobenius.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneFrobeniusTwistBijectiveRelFrobenius.lean#L16-L23

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_ae.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneFunctorBaseFunctorPropertiesStatement
import Definitions.hex_75.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneBaseChangeBasisStatement
import Definitions.hex_09.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneFrobeniusTwistBijectiveRelFrobenius
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
open GlobalTheory GlobalTheory.Dieu

theorem GlobalTheory.Dieu.wittMap_frobRing_bijective (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] : Function.Bijective (WittVector.map (p := p) (frobRing (p_eq_zero p k))) := by sorry
