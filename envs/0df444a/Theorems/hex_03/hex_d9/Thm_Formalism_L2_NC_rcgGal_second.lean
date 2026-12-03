-- Prove2me | Theorems.hex_03.hex_d9.Thm_Formalism_L2_NC_rcgGal_second
-- name    : Formalism.L2.NC.rcgGal_second
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:52:37.971654+00:00
-- url     : https://prove2.me/theorems/03d983c8-941d-558c-99f7-21fad7fcc91b
-- title:
--   NC: rcg Gal second
-- statement:
--   The NC construction uses the rcg Gal second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingSpecSidedEmbeddingFixedField.lean#L255-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingSpecSidedEmbeddingFixedField.lean#L255-L268

import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
import Definitions.hex_2c.hex_5b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingSpecSidedEmbeddingFixedField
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

theorem Formalism.L2.NC.rcgGal_second (D : D7) (s : D.ntw.Tw) (Q : Finset (HeightOneSpectrum (𝓞 D.host.E)))
    (hQ : ∀ v ∈ Q, v ∉ placesOver D.host.E (D.ntw.l s)) :
    Finite (RCGGal D.ntw.cc (D.ntw.l s) (Q : Set (HeightOneSpectrum (𝓞 D.host.E)))) ∧
      (∀ x : RCGGal D.ntw.cc (D.ntw.l s) (Q : Set (HeightOneSpectrum (𝓞 D.host.E))), ∃ n : ℕ, x ^ (D.ntw.l s ^ n) = 1) ∧
      IsOpen ((artGal D.ntw.cc (D.ntw.l s) (Q : Set (HeightOneSpectrum (𝓞 D.host.E)))).ker : Set (G D.host.E D.nd.Om)) ∧
      AntiHom D.ntw.cc (artGal D.ntw.cc (D.ntw.l s) (Q : Set (HeightOneSpectrum (𝓞 D.host.E)))) ∧
      UnrOut (artGal D.ntw.cc (D.ntw.l s) (Q : Set (HeightOneSpectrum (𝓞 D.host.E)))) (Q : Set (HeightOneSpectrum (𝓞 D.host.E))) ∧
      Function.Surjective (artGal D.ntw.cc (D.ntw.l s) (Q : Set (HeightOneSpectrum (𝓞 D.host.E)))) := by sorry
