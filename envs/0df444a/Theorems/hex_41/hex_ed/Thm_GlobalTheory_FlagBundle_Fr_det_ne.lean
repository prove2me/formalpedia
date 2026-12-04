-- Prove2me | Theorems.hex_41.hex_ed.Thm_GlobalTheory_FlagBundle_Fr_det_ne
-- name    : GlobalTheory.FlagBundle.Fr.det_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:13:22.931075+00:00
-- url     : https://prove2.me/theorems/41edbee9-9a12-5cc7-933f-66786ccedbfb
-- title:
--   Fr: det ne
-- statement:
--   The Fr construction uses the det ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValRSpMapFromSpecStalk.lean#L167-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValRSpMapFromSpecStalk.lean#L167-L171

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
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
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
variable {ι : Type} {m : ι → ℕ}
variable {F : Type} [Field F] {Ω Ω' : Type} [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
open GlobalTheory.FlagBundle.Fr
variable {M : RatModel F Ω} {k : ι → ℕ}
variable (S : Fr M m k)
variable {S} {z : M.Z} {A A' : Mat m Ω}

theorem GlobalTheory.FlagBundle.Fr.det_ne (h : A ∈ S.S z) (τ : ι) : (A τ).det ≠ 0 := by sorry
