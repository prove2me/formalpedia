-- Prove2me | Theorems.hex_23.hex_14.Thm_GlobalTheory_LKMid_charpoly_psi_eq_map_pol
-- name    : GlobalTheory.LKMid.charpoly_psi_eq_map_pol
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:11.605148+00:00
-- url     : https://prove2.me/theorems/231416b0-98f6-5074-b398-6fd85e6514fd
-- title:
--   LKMid: charpoly psi eq map pol
-- statement:
--   The LKMid construction uses the charpoly psi eq map pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEigenbasisPsiInfinitePlaceDistinctRoots.lean#L16-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEigenbasisPsiInfinitePlaceDistinctRoots.lean#L16-L74

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_74.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixDiagonalizableOfCharpolyEqProdDistinct
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardRootsMapPol
import Definitions.hex_ef.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenbasisPsiInfinitePlaceDistinctRoots
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount Polynomial
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKMid.charpoly_psi_eq_map_pol (G : HTGroup p) (P : Pair G) (v : InfinitePlace G.F) :
    (G.psi v (P.γ : G.C)).charpoly = P.pol.map v.embedding := by sorry
