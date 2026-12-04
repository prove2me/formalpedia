-- Prove2me | solution 1 for GlobalTheory.RayMaximal.unramIn_of_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:15:05.873747+00:00
-- url     : https://prove2.me/submissions/77c10861-1fcb-4217-9ccf-b59f0ef80127

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
import Definitions.hex_25.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotInjectiveTwoPrimesEqualNormCofinite
import Definitions.hex_ac.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwoPrimesSameNormOfTrivialFrobenius
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureFrobeniusElementsEqTop
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd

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
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.FieldSize
open GlobalTheory GlobalTheory.RayMaximal
open GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.RayFieldCompare
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.RayMaximal
theorem _root_.solution {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M] [Algebra K L] [Algebra K M]
    [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M] {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h : UnramIn M 𝔭) : UnramIn L 𝔭 := by
  rintro σ ⟨P, hP, hPo, hσ⟩
  have := 𝔭.isMaximal
  obtain ⟨⟨Q, hQ, hQo⟩⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 M)))
  have hQo' : Q.LiesOver 𝔭.asIdeal := Ideal.LiesOver.trans Q P 𝔭.asIdeal
  have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ 𝔭.ne_bot
  have : P.IsMaximal := hP.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot P)
  have : Q.IsMaximal := hQ.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q)
  have h1 : Q.inertia (M ≃ₐ[K] M) = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun τ hτ => h τ ⟨Q, hQ, hQo', hτ⟩
  have h2 := Ideal.card_inertia_eq_ramificationIdxIn (G := M ≃ₐ[K] M) 𝔭.asIdeal Q
  have h3 := Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) 𝔭.asIdeal P
  rw [h1, Subgroup.card_bot, Ideal.ramificationIdxIn_eq_ramificationIdx _ Q (M ≃ₐ[K] M),
    Ideal.ramificationIdx_tower P Q] at h2
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ P (L ≃ₐ[K] L), Nat.eq_one_of_mul_eq_one_right h2.symm,
    Subgroup.card_eq_one] at h3
  exact (Subgroup.eq_bot_iff_forall _).1 h3 σ hσ
end GlobalTheory.RayMaximal
