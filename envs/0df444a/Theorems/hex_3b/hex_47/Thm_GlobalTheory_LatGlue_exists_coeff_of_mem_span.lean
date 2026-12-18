-- Prove2me | Theorems.hex_3b.hex_47.Thm_GlobalTheory_LatGlue_exists_coeff_of_mem_span
-- name    : GlobalTheory.LatGlue.exists_coeff_of_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:20:52.449484+00:00
-- url     : https://prove2.me/theorems/3b478db3-453f-57e9-8fa2-efbd5d187f16
-- title:
--   Lat Glue: exists coeff of mem span
-- statement:
--   The Lat Glue construction uses the exists coeff of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescendedLatticesFamily.lean#L32-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescendedLatticesFamily.lean#L32-L58

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMapMemLocalSpan
import Definitions.hex_0c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedLatticesFamily
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent GlobalTheory.LatGlue
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG)
open GlobalTheory GlobalTheory.LatGlue

theorem GlobalTheory.LatGlue.exists_coeff_of_mem_span {R B : Type} [CommRing R] [CommRing B] [IsDomain B] (ψ : R →+* B) {h m : ℕ}
    (P : Submodule R (Fin h → R)) (c : R) (hc : ψ c ≠ 0) (S : Matrix (Fin m) (Fin h) R) (Q : Matrix (Fin h) (Fin m) R)
    (hS : ∀ u ∈ P, ∃ r : Fin m → R, S.mulVec u = c • r) (hQ : ∀ x : Fin h → R, Q.mulVec (S.mulVec x) = c • x)
    (w : Fin h → B) (hw : w ∈ Submodule.span B {y | ∃ u ∈ P, y = fun i => ψ (u i)}) :
    ∃ t : Fin m → B, (S.map ψ).mulVec w = ψ c • t ∧ w = (Q.map ψ).mulVec t := by sorry
