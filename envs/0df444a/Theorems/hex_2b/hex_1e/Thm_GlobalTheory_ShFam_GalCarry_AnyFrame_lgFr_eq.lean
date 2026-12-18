-- Prove2me | Theorems.hex_2b.hex_1e.Thm_GlobalTheory_ShFam_GalCarry_AnyFrame_lgFr_eq
-- name    : GlobalTheory.ShFam.GalCarry.AnyFrame.lgFr_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:48:30.820557+00:00
-- url     : https://prove2.me/theorems/2b1e3657-f92d-54e3-8386-b28331878c33
-- title:
--   Any Frame: lg Fr eq
-- statement:
--   The Any Frame construction uses the lg Fr eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriEquationLogIndependent.lean#L115-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriEquationLogIndependent.lean#L115-L186

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_ad.hex_85.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentOfCutSec
import Definitions.hex_80.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriEquationLogIndependent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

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
variable {Z : Model Xo c (algebraMap (𝓞 c.F) c.F)} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F}
  (Y : FlagCpt Z e)

theorem GlobalTheory.ShFam.GalCarry.AnyFrame.lgFr_eq (w : Sym E →₀ ℤ) (v : HeightOneSpectrum (𝓞 F)) (ε : Ext v) (y : AlgPt Y.Y) [Fact (resP v).Prime]
    {χ χ₁ : c.F →+* Y.Y.X.presheaf.stalk (below y.1)}
    (f : EigFrame Z χ (stalkPt Y.Y (below y.1) ≫ Y.π ≫ genι Z))
    (f₁ : EigFrame Z χ₁ (stalkPt Y.Y (below y.1) ≫ Y.π ≫ genι Z))
    (t t₁ : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Y.Y.Fnˣ) (hw : ∀ a ∈ w.support, a.2.2.isLeft = true)
    (a : f.Tri (algebraMap (Y.Y.X.presheaf.stalk (below y.1)) Y.Y.X.functionField) Y.f0 t)
    (a₁ : f₁.Tri (algebraMap (Y.Y.X.presheaf.stalk (below y.1)) Y.Y.X.functionField) Y.f0 t₁)
    (ht : ∀ τ i, (Y.gr τ i).IsEqn (below y.1) (t τ i)) :
    lgFr Y w v ε y f₁ t₁ = lgFr Y w v ε y f t := by sorry
