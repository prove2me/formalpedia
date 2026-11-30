-- Prove2me | Theorems.hex_28.hex_14.Thm_UpperTheory_Gal_crystallineComparison_splitMap_tmul
-- name    : UpperTheory.Gal.crystallineComparison.splitMap_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:21:44.377075+00:00
-- url     : https://prove2.me/theorems/281432fe-8e6d-4da0-af7c-b9e740d1227e
-- title:
--   crystalline Comparison: split Map tmul
-- statement:
--   The crystalline Comparison construction uses the split Map tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/GenericMulOfProd.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/GenericMulOfProd.lean#L46-L47

import Mathlib
import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericMulOfProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.crystallineComparison
variable {R S B I : Type} [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra R B]

theorem UpperTheory.Gal.crystallineComparison.splitMap_tmul (z : I → (S →ₐ[R] B)) (b : B) (s : S) (i : I) : splitMap z (b ⊗ₜ s) i = b * z i s := by sorry
