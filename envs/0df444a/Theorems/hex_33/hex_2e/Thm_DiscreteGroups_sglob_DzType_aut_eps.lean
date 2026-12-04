-- Prove2me | Theorems.hex_33.hex_2e.Thm_DiscreteGroups_sglob_DzType_aut_eps
-- name    : DiscreteGroups.sglob.DzType.aut_eps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:56:11.432557+00:00
-- url     : https://prove2.me/theorems/332e5d9d-f152-5a8b-9a4d-08623ff2dd67
-- title:
--   Dz Type: aut eps
-- statement:
--   The Dz Type construction uses the aut eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzMatchCut.lean#L237-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzMatchCut.lean#L237-L247

import Mathlib
import Definitions.hex_fe.hex_b6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTypeCut
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
  GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem DiscreteGroups.sglob.DzType.aut_eps (HFP : FinPair) (HR : Red) {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ}
    [Fact g.Prime] (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i) (ψ₀ : AddChar (ZMod g) Circle) (h₀ : ψ₀ ≠ 1)
    (ψ : AddChar (w.adicCompletion E) Circle) (hc : Continuous ψ) (hl : Lifts1 i ψ₀ ψ) (m : ℕ)
    (τ : FDRep ℂ (Gn g (m + 1))) (hτ : IsCusp τ.character) (γ : ℂ) (hγ : IsGamma ψ₀ τ γ)
    (σ : IrrRep (GL (Fin (m + 1)) (w.adicCompletion E))) (hσ : IsCuspidal σ.ρ)
    (hs : GlobalTheory.SerSys.TameGen.Inflates (σ.ρ.comp (Matrix.GeneralLinearGroup.map i.toRingHom)) τ)
    (τ₀ : IrrRep (GL (Fin m) (w.adicCompletion E))) (ω : (w.adicCompletion E)ˣ →* ℂˣ) (hω : HasCentralChar τ₀.ρ ω)
    (hv : HasCellVec i ψ τ₀.ρ) (e : ℂ) (he : HasPairEps ψ σ.ρ τ₀.ρ e) :
    (g : ℂ) ^ (m * (m + 1) ^ 2 / 2) * ((ω (-1) : ℂ) ^ m * e) = γ ^ m := by sorry
