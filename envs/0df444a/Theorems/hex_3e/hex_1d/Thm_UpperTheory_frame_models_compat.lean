-- Prove2me | Theorems.hex_3e.hex_1d.Thm_UpperTheory_frame_models_compat
-- name    : UpperTheory.frame_models_compat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T06:51:51.433268+00:00
-- url     : https://prove2.me/theorems/3e1d0e17-2e84-5989-ae0a-22e39d22e89a
-- title:
--   Upper Theory: frame models compat
-- statement:
--   The Upper Theory construction uses the frame models compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FrameModelsCompat.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FrameModelsCompat.lean#L37-L44

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_a5.hex_6e.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameModelsCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical

theorem UpperTheory.frame_models_compat :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O₁ O₂ : Type) [CommRing O₁] [CommRing O₂] (β₁ : O₁ →+* c.F) (β₂ : O₂ →+* c.F) (Z₁ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β₁) (Z₂ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β₂) (R : Type) [CommRing R] (y : Sp R ⟶ Xo.XF c) (f : c.F →+* R) (u₂ : Vecs Dw Z₂.t R), LocM.IsFrame Z₂.t f (y ≫ Z₂.j) u₂ → ∃ u₁ : Vecs Dw Z₁.t R, LocM.IsFrame Z₁.t f (y ≫ Z₁.j) u₁ ∧ ∀ σ i, Transp Z₁ Z₂ y (u₁ σ i) (u₂ σ i) := by sorry
