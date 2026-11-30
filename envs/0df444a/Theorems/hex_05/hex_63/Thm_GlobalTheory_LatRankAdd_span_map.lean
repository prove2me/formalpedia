-- Prove2me | Theorems.hex_05.hex_63.Thm_GlobalTheory_LatRankAdd_span_map
-- name    : GlobalTheory.LatRankAdd.span_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:26:55.038712+00:00
-- url     : https://prove2.me/theorems/05631fc9-bcf5-5c43-893d-aa9852bbd2ef
-- title:
--   Lat Rank Add: span map
-- statement:
--   The Lat Rank Add construction uses the span map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeRankAdditiveExact.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeRankAdditiveExact.lean#L50-L55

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

theorem GlobalTheory.LatRankAdd.span_map {V' : Type} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V']
    [IsScalarTower (𝓞 K) K V'] (q : V →ₗ[K] V') (W : Submodule (𝓞 K) V) :
    Submodule.span K ((W.map (q.restrictScalars (𝓞 K)) : Submodule (𝓞 K) V') : Set V')
      = (Submodule.span K (W : Set V)).map q := by sorry
