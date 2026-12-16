-- Prove2me | Theorems.hex_2f.hex_56.Thm_GlobalTheory_MumBil_formKey
-- name    : GlobalTheory.MumBil.formKey
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:27:23.018486+00:00
-- url     : https://prove2.me/theorems/2f56fcb4-f6ef-597e-88fb-865166283e30
-- title:
--   Mum Bil: form Key
-- statement:
--   The Mum Bil construction uses the form Key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordLambdaBilinearIntegralCombinations.lean#L212-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordLambdaBilinearIntegralCombinations.lean#L212-L222

import Mathlib
import Definitions.hex_91.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinProdIsGen
import Definitions.hex_e7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordLambdaBilinearIntegralCombinations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumBil
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}

theorem GlobalTheory.MumBil.formKey {U A : Type} [CommGroup U] {r : ℕ} (f : A → A → U) (hsym : ∀ x y, f x y = f y x) (P Q : A)
    (p : Fin r → A) (m n : Fin r → ℤ) :
    f P Q * (∏ k, (f (p k) Q ^ m k)⁻¹) *
      ∏ k, (f Q (p k) ^ m k * ∏ l, (f (p l) (p k) ^ (m k * n l))⁻¹) =
    f P Q * ∏ k, ∏ l, (f (p k) (p l) ^ (m k * n l))⁻¹ := by sorry
