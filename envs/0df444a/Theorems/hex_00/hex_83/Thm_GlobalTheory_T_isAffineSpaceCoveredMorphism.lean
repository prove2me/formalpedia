-- Prove2me | Theorems.hex_00.hex_83.Thm_GlobalTheory_T_isAffineSpaceCoveredMorphism
-- name    : GlobalTheory.T.isAffineSpaceCoveredMorphism
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:29:25.525714+00:00
-- url     : https://prove2.me/theorems/0083f70f-438e-52ce-ad54-a254de7fcc92
-- title:
--   T: is Affine Space Covered Morphism
-- statement:
--   The T construction uses the is Affine Space Covered Morphism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAffineSpaceCoveredMorphismStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAffineSpaceCoveredMorphismStatement.lean#L6-L7

import Mathlib
import Definitions.hex_37.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAffineSpaceCoveredMorphism
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_33.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAffineSpaceCoveredMorphismStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isAffineSpaceCoveredMorphism : ∀ (F Ω Ω' : Type) [Field F] [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω'] (M : RatModel F Ω) (M' : RatModel F Ω') (φ : Ω →ₐ[F] Ω') (f : M'.Z ⟶ M.Z) (J : Type) [Fintype J] [DecidableEq J] (EE : M.Lat J) (s : J → Ω'), ProjBundle M EE M' φ f s → AffCover M M' φ f (Fintype.card J - 1) := by sorry
