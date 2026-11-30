-- Prove2me | Theorems.hex_48.hex_c1.Thm_Formalism_L2_NC_Xv_read
-- name    : Formalism.L2.NC.Xv_read
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:11:10.304857+00:00
-- url     : https://prove2.me/theorems/48c1e01d-ba0e-5cfd-a27f-51b16a9207ad
-- title:
--   NC: Xv read
-- statement:
--   The NC construction uses the Xv read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingSpecSidedEmbeddingFixedField.lean#L198-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingSpecSidedEmbeddingFixedField.lean#L198-L209

import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
import Definitions.hex_2c.hex_5b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingSpecSidedEmbeddingFixedField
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
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC

theorem Formalism.L2.NC.Xv_read {D : D7} {K : NChiData D} (T : NormalizedCharacterCompatibility D K) (s : D.ntw.Tw) (lam : D.ntw.abelian₂ s) :
    ∃ B : Finset (HeightOneSpectrum (𝓞 D.host.E)), ∀ P ∉ B, ∃ α : ℂ, (K.lamH s lam).At P α ∧ ∃ x : ↥D.LL0,
      complexEmbeddingRestrictedToSubfield D x = α⁻¹ ∧
      ∀ σ : G D.host.E D.nd.Om, IsFrob (F := D.host.E) (D.nd.plOm.1 P) (normV P) σ →
        algebraMap (D.ntw.O s) (FractionRing (D.ntw.O s)) (D.ntw.Xv s lam P) = K.embO s (D.ntw.sideL s lam) x := by sorry
