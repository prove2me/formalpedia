-- Prove2me | Theorems.hex_15.hex_48.Thm_DiscreteGroups_sglob_DzType_one_ratio
-- name    : DiscreteGroups.sglob.DzType.one_ratio
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T21:19:59.780472+00:00
-- url     : https://prove2.me/theorems/1548f1d4-5ef3-5041-a433-c76034e720eb
-- title:
--   Dz Type: one ratio
-- statement:
--   The Dz Type construction uses the one ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/OneRatio.lean#L20-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/OneRatio.lean#L20-L252

import Mathlib
import Definitions.hex_35.hex_32.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalOne
import Definitions.hex_42.hex_3a.Def_Development_DiscreteGroups_GlobalIrreducibility_OneRatio
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil Module ValuativeRel GlobalTheory.SmGL GlobalTheory.Whittaker
set_option linter.all false
set_option maxHeartbeats 4000000
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem DiscreteGroups.sglob.DzType.one_ratio (hQ : ResIso) (hA : ArtExists) (hTR : TameRec) {E E' Ω : Type} [Field E] [NumberField E]
    [IsTotallyComplex E] [Field E'] [NumberField E'] [Field Ω] [Algebra E E'] [Algebra E Ω] [Algebra E' Ω]
    [IsScalarTower E E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω] (g : ℕ) [Fact g.Prime]
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w)
    (w' : HeightOneSpectrum (𝓞 E')) (h' : IsPlaceOver A w')
    (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i) (n : ℕ) (hn2 : 2 ≤ n)
    (hg : ((g : ℕ) : 𝓞 E') ∉ w'.asIdeal ^ 2) (hN : normV w' = g ^ n)
    (a' : Weil h' →* (w'.adicCompletion E')ˣ) (ha' : IsLocalArtin h' a')
    (K : Type) [Field K] [Algebra (ZMod g) K] (red : 𝓞 E' →+* K) (hr : Function.Surjective red)
    (hk : RingHom.ker red = w'.asIdeal)
    (a : Weil h →* (w.adicCompletion E)ˣ) (ha : IsLocalArtin h a) (ε : EpsFamily A) (hε : IsDeligneEps ε)
    (ψ₀ : AddChar (ZMod g) Circle) (h₀ : ψ₀ ≠ 1) (ψ : AddChar (w.adicCompletion E) Circle) (hψc : Continuous ψ)
    (hψ1 : ψ ≠ 1) (y : WD h) (hirr : IsIrrWD y) (htame : IsTameWD y) (hdim : y.lpDim = n)
    (ξ : Kˣ →* ℂˣ) (hξ : GlobalTheory.Published.IsRegularChar g n ξ)
    (hξf : ∀ (t : Ine (F := E') A) (x : 𝓞 E') (z : Kˣ), red x = z →
        Valued.v ((a' (ineIncl h' t) : w'.adicCompletion E') - algebraMap E' (w'.adicCompletion E') (x : E')) < 1 →
        y.inePol (AlgEquiv.restrictScalars E (t : G E' Ω)) =
          ∏ j ∈ Finset.range n, (X - C ((ξ (z ^ g ^ j) : ℂˣ) : ℂ)))
    (χ₀ : (ZMod g)ˣ →* ℂˣ) (χ : (w.adicCompletion E)ˣ →* ℂˣ) (hχ : IsSmoothChar χ) (hlc : LiftsChar i χ₀ χ)
    (c : ℂˣ) :
    ∃ r : ℕ, 0 < r ∧
      ((ε E w h ψ ((y.lpTwist (χ.comp a) (ha.smooth hχ)).lpTwist (unrChar h c) (isSmooth_unrChar h c)) : ℂ) *
        gs ψ₀ ξ⁻¹) ^ r =
      ((ε E w h ψ (y.lpTwist (unrChar h c) (isSmooth_unrChar h c)) : ℂ) * gs ψ₀ (ξ * nmChar K χ₀)⁻¹) ^ r := by sorry
