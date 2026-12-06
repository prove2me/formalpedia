-- Prove2me | Theorems.hex_07.hex_4a.Thm_DiscreteGroups_sglob_DzType_eps_ind_step
-- name    : DiscreteGroups.sglob.DzType.eps_ind_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T18:48:05.591914+00:00
-- url     : https://prove2.me/theorems/074a4f81-356a-5ea5-a13a-f7d21ef4b53a
-- title:
--   Dz Type: eps ind step
-- statement:
--   The Dz Type construction uses the eps ind step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalInd.lean#L16-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalInd.lean#L16-L53

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_88.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTransportFieldIso
import Definitions.hex_fa.hex_4d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalInd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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
  GlobalTheory.PRep GlobalTheory.SplitWeil Module
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem DiscreteGroups.sglob.DzType.eps_ind_step {E L Ω : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] [Algebra L Ω] [IsAlgClosure L Ω] [Algebra E L] [IsScalarTower E L Ω]
    {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w) {v : HeightOneSpectrum (𝓞 L)}
    (hv : IsPlaceOver A v) (hL : IsLocalExt L h) {ε : EpsFamily A} (hε : IsDeligneEps ε)
    {ψ : AddChar (w.adicCompletion E) Circle} (hc : Continuous ψ) (h1 : ψ ≠ 1)
    {ψL : AddChar (v.adicCompletion L) Circle} (hcL : Continuous ψL)
    (hψL : ∀ z : L, ψL (algebraMap L _ z) = ψ (algebraMap E _ (Algebra.trace E L z)))
    (r : Weil hv →* Weil h) (hr : ∀ (σ : Weil hv) (z : Ω), (r σ : G E Ω) z = (σ : G L Ω) z)
    (hrs : ∀ (M : Type) [Monoid M] (f : Weil h →* M), IsSmooth f → IsSmooth (f.comp r))
    {m : ℕ} (hm : m = Module.finrank E L) (b : WDRep h (Fin m → ℂ)) (v₀ : Fin m → ℂ)
    (hsp : Submodule.span ℂ (Set.range fun σ => b.ρ σ v₀) = ⊤)
    (ξL₀ : Weil hv →* ℂˣ) (hξ : ∀ σ, b.ρ (r σ) v₀ = (ξL₀ σ : ℂ) • v₀)
    (ν₁ ν₂ : Weil h →* ℂˣ) (hν₁ : IsSmooth ν₁) (hν₂ : IsSmooth ν₂) :
    ∃ (hs₁ : IsSmooth (ξL₀ * ν₁.comp r)) (hs₂ : IsSmooth (ξL₀ * ν₂.comp r)),
      ε E w h ψ (WD.mk (b.twist ν₁ hν₁)) * ε L v hv ψL (WD.lpOfChar hv (ξL₀ * ν₂.comp r) hs₂) =
        ε E w h ψ (WD.mk (b.twist ν₂ hν₂)) * ε L v hv ψL (WD.lpOfChar hv (ξL₀ * ν₁.comp r) hs₁) := by sorry
