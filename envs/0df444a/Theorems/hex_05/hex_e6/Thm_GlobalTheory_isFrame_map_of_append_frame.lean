-- Prove2me | Theorems.hex_05.hex_e6.Thm_GlobalTheory_isFrame_map_of_append_frame
-- name    : GlobalTheory.isFrame_map_of_append_frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:36:08.768744+00:00
-- url     : https://prove2.me/theorems/05e6e918-a777-5f07-870a-fee805cb1939
-- title:
--   Global Theory: is Frame map of append frame
-- statement:
--   The Global Theory construction uses the is Frame map of append frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrameMapOfAppend.lean#L12-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrameMapOfAppend.lean#L12-L62

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_d2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrameMapOfAppend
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
open GlobalTheory

theorem GlobalTheory.isFrame_map_of_append_frame (K : Type) [Field K] [NumberField K] (m m' : ℕ)
    (q : (Fin m → K) →ₗ[K] (Fin m' → K)) (W : Submodule (𝓞 K) (Fin m → K)) (s t : ℕ)
    (a : Fin s → Fin m → K) (b : Fin t → Fin m → K)
    (ha : IsFrame K (W ⊓ (LinearMap.ker q).restrictScalars (𝓞 K)) a)
    (hab : IsFrame K W (Fin.append a b)) :
    IsFrame K (W.map (q.restrictScalars (𝓞 K))) (q ∘ b) := by sorry
