-- Prove2me | Theorems.hex_3d.hex_21.Thm_GlobalTheory_T_exists_smoothLift_hom_affinePair
-- name    : GlobalTheory.T.exists_smoothLift_hom_affinePair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T15:48:57.254551+00:00
-- url     : https://prove2.me/theorems/3d212d47-200f-5b89-b576-9dd271999489
-- title:
--   T: exists smooth Lift hom affine Pair
-- statement:
--   The T construction uses the exists smooth Lift hom affine Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothLiftHomAffinePairStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothLiftHomAffinePairStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothLiftHomAffinePair
import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_e6.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothLiftHomAffinePairStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_smoothLift_hom_affinePair : ∀ (D D' : Data) (Λ : Lift D) (Λ' : Lift D') (σ : D.R →+* D'.R) (φ : D'.X ⟶ D.X) (φ₀ : D'.X₀ ⟶ D.X₀) (hφ : φ ≫ D.s = D'.s ≫ spMap σ) (m : IsMor D.κ D.t D'.κ D'.t σ φ₀), φ₀ ≫ D.i = D'.i ≫ φ → ∀ p : Pair φ, ∃ θ : Λ.L.obj (Opposite.op p.1.2) ⟶ m.obj (Λ'.L.obj (Opposite.op p.1.1)), ∀ a, θ.φ (Λ.e (Opposite.op p.1.2) a) = Λ'.e (Opposite.op p.1.1) (_root_.GlobalTheory.CechDR.secPull D.s D'.s p a) := by sorry
