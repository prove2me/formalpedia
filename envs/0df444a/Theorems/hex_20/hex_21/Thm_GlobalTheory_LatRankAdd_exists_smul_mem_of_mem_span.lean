-- Prove2me | Theorems.hex_20.hex_21.Thm_GlobalTheory_LatRankAdd_exists_smul_mem_of_mem_span
-- name    : GlobalTheory.LatRankAdd.exists_smul_mem_of_mem_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:26:54.385131+00:00
-- url     : https://prove2.me/theorems/202178e6-3c6c-5ae7-9835-aedcb0777238
-- title:
--   Lat Rank Add: exists smul mem of mem span
-- statement:
--   The Lat Rank Add construction uses the exists smul mem of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeRankAdditiveExact.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeRankAdditiveExact.lean#L17-L25

import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_c7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaleInto
import Definitions.hex_38.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRankAdditiveExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LatRankAdd
open Module
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem GlobalTheory.LatRankAdd.exists_smul_mem_of_mem_span (W : Submodule (𝓞 K) V) {x : V}
    (hx : x ∈ Submodule.span K (W : Set V)) : ∃ d : 𝓞 K, d ≠ 0 ∧ d • x ∈ W := by sorry
