-- Prove2me | Theorems.hex_24.hex_b9.Thm_DiscreteGroups_sglob_DzType_unram_place
-- name    : DiscreteGroups.sglob.DzType.unram_place
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:07:30.223204+00:00
-- url     : https://prove2.me/theorems/24b97bb1-d760-5bc8-b947-9186c1fd49b5
-- title:
--   Dz Type: unram place
-- statement:
--   The Dz Type construction uses the unram place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalUnr.lean#L19-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalUnr.lean#L19-L183

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_cb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockValAe
import Definitions.hex_28.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIneEq
import Definitions.hex_10.hex_75.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalUnr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open scoped Pointwise
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
set_option linter.deprecated false

theorem DiscreteGroups.sglob.DzType.unram_place {E L Ω : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Field Ω] [Algebra E L]
    [Algebra E Ω] [Algebra L Ω] [IsScalarTower E L Ω] [IsAlgClosure E Ω] [IsAlgClosure L Ω] (g : ℕ) [Fact g.Prime]
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (v : HeightOneSpectrum (𝓞 L))
    (hv : IsPlaceOver A v) (hL : IsLocalExt L h)
    (hI : ∀ σ ∈ Ine (F := E) A, ∀ x : L, (σ : G E Ω) (algebraMap L Ω x) = algebraMap L Ω x)
    (hgw : ((g : ℕ) : 𝓞 E) ∉ w.asIdeal ^ 2) (hN : normV w = g) :
    ((g : ℕ) : 𝓞 L) ∈ v.asIdeal ∧ ((g : ℕ) : 𝓞 L) ∉ v.asIdeal ^ 2 ∧ normV v = g ^ Module.finrank E L := by sorry
