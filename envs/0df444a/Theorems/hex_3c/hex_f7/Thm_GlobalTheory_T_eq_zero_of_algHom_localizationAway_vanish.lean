-- Prove2me | Theorems.hex_3c.hex_f7.Thm_GlobalTheory_T_eq_zero_of_algHom_localizationAway_vanish
-- name    : GlobalTheory.T.eq_zero_of_algHom_localizationAway_vanish
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:17:44.654512+00:00
-- url     : https://prove2.me/theorems/3cf7997e-fa67-5194-99a1-5ef4f48a805b
-- title:
--   T: eq zero of alg Hom localization Away vanish
-- statement:
--   The T construction uses the eq zero of alg Hom localization Away vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfAlgHomLocalizationAwayVanishStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfAlgHomLocalizationAwayVanishStatement.lean#L16-L17

import Mathlib
import Definitions.hex_8b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgHomLocalizationAwayVanish
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_68.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgHomLocalizationAwayVanishStatement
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_zero_of_algHom_localizationAway_vanish : ∀ (R K C : Type) [CommRing R] [Field K] [Algebra R K] [CommRing C] [Algebra R C], (∀ a : C, (∀ ψ : C →ₐ[R] K, ψ a = 0) → a = 0) → ∀ (e : C) (y : Localization.Away e), (∀ χ : Localization.Away e →ₐ[R] K, χ y = 0) → y = 0 := by sorry
