-- Prove2me | Theorems.hex_15.hex_8d.Thm_GlobalTheory_ShFam_GalCarry_AnyFrame_lnStep_change
-- name    : GlobalTheory.ShFam.GalCarry.AnyFrame.lnStep_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:49:36.082806+00:00
-- url     : https://prove2.me/theorems/158d8cd4-1830-5372-95b2-20908dd54bba
-- title:
--   Any Frame: ln Step change
-- statement:
--   The Any Frame construction uses the ln Step change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriEquationLogIndependent.lean#L39-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriEquationLogIndependent.lean#L39-L61

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_ad.hex_85.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentOfCutSec
import Definitions.hex_80.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriEquationLogIndependent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.AnyFrame
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.ShFam.GalCarry.AnyFrame.lnStep_change {Z : Model Xo c (algebraMap (𝓞 c.F) c.F)} {R : Type} [CommRing R] {φ φ' : c.F →+* R}
    {x : Sp R ⟶ Z.X} (f₁ : EigFrame Z φ x) (f : EigFrame Z φ' x) (u : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Rˣ)
    (hc : ∀ τ i, ∃ cf : Fin (Dw.mult τ) → R, cf i = u τ i ∧ (∀ k, i < k → cf k = 0) ∧
      IsCombAtG Z.t x (f₁.v τ) cf (f.v τ i))
    (p : ℕ) [Fact p.Prime] (ψ : R →+* ℂ_[p]) (b : Bool) (τ : E →+* ℂ) (k : ℕ) (hk : k < Dw.mult τ) :
    lnStep Z.t (spMap ψ ≫ x) (fun τ i => spMap (dualMap ψ) ≫ f.v τ i) p b (.inl (τ, k)) =
      Real.log ‖ψ (u τ ⟨k, hk⟩)‖ +
        lnStep Z.t (spMap ψ ≫ x) (fun τ i => spMap (dualMap ψ) ≫ f₁.v τ i) p b (.inl (τ, k)) := by sorry
