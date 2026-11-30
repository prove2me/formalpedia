-- Prove2me | solution 1 for GlobalTheory.T.lie_value_pullback_field_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:23:03.1828+00:00
-- url     : https://prove2.me/submissions/3dfb40e2-74f8-4566-b5e8-b9b72b8ceb4b

import Mathlib
import Definitions.hex_60.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieValuePullbackFieldExt
import Mathlib
import Definitions.hex_de.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelComplexBaseChange
import Definitions.hex_96.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtComplexEmbedding
import Definitions.hex_90.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieValuePullbackFieldExtStatement
import Theorems.hex_5d.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_LieSigma_ValBC_valAt_field_map
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (G : Over X) [GrpObj G] (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li) (K K' : Type) [Field K] [Field K'] (w : Sp K ⟶ X) (f : K →+* K') (a : Li) (v : epsAt w ⟶ G), M.ValAt w a v → M.ValAt (spMap f ≫ w) a (GlobalTheory.CompanionTheory.Ar.LieSigma.pullEps f w ≫ v) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.LieSigma.ValBC.valAt_field_map | exact GlobalTheory.CompanionTheory.Ar.LieSigma.ValBC.valAt_field_map | (intros; apply GlobalTheory.CompanionTheory.Ar.LieSigma.ValBC.valAt_field_map <;> assumption)
end _root_.GlobalTheory.T
