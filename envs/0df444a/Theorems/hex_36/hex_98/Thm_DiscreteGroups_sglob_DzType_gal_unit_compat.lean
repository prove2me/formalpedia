-- Prove2me | Theorems.hex_36.hex_98.Thm_DiscreteGroups_sglob_DzType_gal_unit_compat
-- name    : DiscreteGroups.sglob.DzType.gal_unit_compat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:56:16.111518+00:00
-- url     : https://prove2.me/theorems/3698013a-0435-53d8-bdd8-c75aa32aa034
-- title:
--   Dz Type: gal unit compat
-- statement:
--   The Dz Type construction uses the gal unit compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/GalUnitCompat.lean#L21-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/GalUnitCompat.lean#L21-L147

import Mathlib
import Definitions.hex_9a.hex_d6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalTR
import Definitions.hex_fb.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalRes
import Definitions.hex_9b.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalFin
import Definitions.hex_28.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIneEq
import Definitions.hex_24.hex_c4.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsIneOfVEqOne
import Definitions.hex_01.hex_04.Def_Development_DiscreteGroups_GlobalIrreducibility_ContinuousResI
import Definitions.hex_1b.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalW
import Definitions.hex_71.hex_02.Def_Development_DiscreteGroups_GlobalIrreducibility_GalUnitCompat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
  GlobalTheory.PRep GlobalTheory.SplitWeil Module ValuativeRel
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem DiscreteGroups.sglob.DzType.gal_unit_compat (hTR : TameRec) {E E' L Ω : Type} [Field E] [NumberField E] [IsTotallyComplex E]
    [Field E'] [NumberField E'] [IsTotallyComplex E'] [Field L] [NumberField L] [IsTotallyComplex L] [Field Ω]
    [Algebra E E'] [Algebra E Ω] [Algebra E' Ω] [IsScalarTower E E' Ω] [Algebra L Ω]
    [IsAlgClosure E Ω] [IsAlgClosure E' Ω] [IsAlgClosure L Ω] (g : ℕ) [Fact g.Prime] (n : ℕ) (hn : 0 < n)
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w)
    (w' : HeightOneSpectrum (𝓞 E')) (h' : IsPlaceOver A w') (v : HeightOneSpectrum (𝓞 L)) (hv : IsPlaceOver A v)
    (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
    (hg : ((g : ℕ) : 𝓞 E') ∉ w'.asIdeal ^ 2) (hN : normV w' = g ^ n)
    (hgv : ((g : ℕ) : 𝓞 L) ∈ v.asIdeal) (hgv2 : ((g : ℕ) : 𝓞 L) ∉ v.asIdeal ^ 2) (hvN : normV v = g ^ n)
    (a : Weil h →* (w.adicCompletion E)ˣ) (ha : IsLocalArtin h a)
    (a' : Weil h' →* (w'.adicCompletion E')ˣ) (ha' : IsLocalArtin h' a')
    (aL : Weil hv →* (v.adicCompletion L)ˣ) (haL : IsLocalArtin hv aL)
    (K : Type) [Field K] [Algebra (ZMod g) K] (red : 𝓞 E' →+* K) (hr : Function.Surjective red)
    (hk : RingHom.ker red = w'.asIdeal)
    (π : Ω) (hπ : π ^ (g ^ n - 1) = (g : Ω))
    (r : Weil hv →* Weil h) (hrr : ∀ (σ : Weil hv) (z : Ω), (r σ : G E Ω) z = (σ : G L Ω) z)
    (κ : 𝓀[v.adicCompletion L] ≃+* K)
    (hκ : ∀ (u : 𝒪[v.adicCompletion L]) (y : 𝓞 L) (x : 𝓞 E'),
      Valued.v ((u : v.adicCompletion L) - algebraMap L (v.adicCompletion L) (y : L)) < 1 →
      A.valuation (algebraMap L Ω (y : L) - algebraMap E' Ω (x : E')) < 1 →
      κ (IsLocalRing.residue 𝒪[v.adicCompletion L] u) = red x)
    (χ₀ : (ZMod g)ˣ →* ℂˣ) (χ : (w.adicCompletion E)ˣ →* ℂˣ) (hlc : LiftsChar i χ₀ χ)
    (x : 𝒪[v.adicCompletion L]ˣ) :
    ∃ (t : Ine (F := L) A) (t' : Ine (F := E') A) (x' : 𝓞 E') (hx0 : red x' ≠ 0),
      aL (ineIncl hv t) = Units.map (algebraMap 𝒪[v.adicCompletion L] (v.adicCompletion L) :
        𝒪[v.adicCompletion L] →* v.adicCompletion L) x ∧
      r (ineIncl hv t) = ineIncl h (resI t') ∧
      Valued.v ((a' (ineIncl h' t') : w'.adicCompletion E') - algebraMap E' (w'.adicCompletion E') (x' : E')) < 1 ∧
      Units.map (κ : 𝓀[v.adicCompletion L] →* K)
        (Units.map (IsLocalRing.residue 𝒪[v.adicCompletion L] : 𝒪[v.adicCompletion L] →* 𝓀[v.adicCompletion L]) x) =
        Units.mk0 (red x') hx0 ∧
      χ (a (r (ineIncl hv t))) = χ₀ (Units.map (Algebra.norm (ZMod g) : K →* ZMod g) (Units.mk0 (red x') hx0)) := by sorry
