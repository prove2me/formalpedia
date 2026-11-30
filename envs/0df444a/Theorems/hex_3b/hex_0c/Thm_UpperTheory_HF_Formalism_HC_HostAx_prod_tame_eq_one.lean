-- Prove2me | Theorems.hex_3b.hex_0c.Thm_UpperTheory_HF_Formalism_HC_HostAx_prod_tame_eq_one
-- name    : UpperTheory.HF.Formalism.HC.HostAx.prod_tame_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:18:45.659308+00:00
-- url     : https://prove2.me/theorems/3b0ccf9a-ce5d-51cc-9bd1-6ee4774ac484
-- title:
--   Host Ax: prod tame eq one
-- statement:
--   The Host Ax construction uses the prod tame eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/MuProdtameeqone.lean#L12-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/MuProdtameeqone.lean#L12-L41

import Definitions.hex_4c.hex_97.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuDefs
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IsRationalUnitaryDeterminantMap
import Definitions.hex_ac.hex_3d.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuSplitsCfacts
import Definitions.hex_5c.hex_d4.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdResidueCharNormOneUnitEqOne
import Definitions.hex_22.hex_c1.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuProdtameeqone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.HF
open NumberField IsDedekindDomain Formalism.HC Formalism.L2.Host GlobalTheory.Mem.Chr GlobalTheory

theorem UpperTheory.HF.Formalism.HC.HostAx.prod_tame_eq_one :
    ∀ {φ : Frame} (H : HostAx φ) (p : ℕ), p.Prime → SplitsC H.E p → ∀ (Q : HeightOneSpectrum (𝓞 H.K)), ((p : ℕ) : 𝓞 H.K) ∈ Q.asIdeal →
      ∀ (ω : (ZMod p)ˣ →* ℂˣ) (θ : ∀ w : HeightOneSpectrum (𝓞 H.E), (𝓞 H.E ⧸ w.asIdeal)ˣ →* ℂˣ),
      (∀ w ∈ aboveF (L := H.E) H.K Q, ∀ (a : ℕ) (ha : a.Coprime p) (b : (𝓞 H.E ⧸ w.asIdeal)ˣ),
        (b : 𝓞 H.E ⧸ w.asIdeal) = Ideal.Quotient.mk w.asIdeal (a : 𝓞 H.E) → θ w b = ω (ZMod.unitOfCoprime a ha)) →
      ∀ ζ : (𝓞 H.E)ˣ, H.IsMu ((ζ : 𝓞 H.E) : H.E) →
        ∏ w ∈ aboveF (L := H.E) H.K Q, θ w (Units.map (Ideal.Quotient.mk w.asIdeal).toMonoidHom ζ) = 1 := by sorry
