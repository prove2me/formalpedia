-- Prove2me | solution 1 for GlobalTheory.T.flat_gen_frame_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:31:33.394204+00:00
-- url     : https://prove2.me/submissions/07393198-5aa4-4115-8dc2-7659f43ff10c

import Mathlib
import Definitions.hex_d6.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatGenFrameIndependent
import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_9d.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatGenFrameIndependentStatement
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_flatGen_ratio_complex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (U : Set (Xo.XF c)) (τ : E →+* ℂ) (φ φ₀ : FrameFn Xo c) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n), IsTypeFn H D.p D.q ty → IsFlatGen U τ φ FU i → IsFlatGen U τ φ₀ FU i → (∀ y : Sp ℂ ⟶ Xo.XF c, y ≫ pullback.snd _ _ = spMap (algebraMap c.F ℂ) → Set.range y ⊆ U → ∃ P, IsPeriod (FU.Di i) ty P ∧ under y = FU.u i P) → ∃ a : ℂ, ∀ y v w, IsFramed U τ (algebraMap c.F ℂ) y v w → φ ℂ y v w = a * φ₀ ℂ y v w := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.flatGen_ratio_complex | exact GlobalTheory.CompanionTheory.Ar.Flat.flatGen_ratio_complex | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.flatGen_ratio_complex <;> assumption)
end _root_.GlobalTheory.T
