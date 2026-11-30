-- Prove2me | Theorems.hex_0a.hex_a3.Thm_GlobalTheory_PlaceIso_exists_isotropic_places
-- name    : GlobalTheory.PlaceIso.exists_isotropic_places
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:36:51.616264+00:00
-- url     : https://prove2.me/theorems/0aa3a37f-03db-570c-b7b4-40b4604c7779
-- title:
--   Place Iso: exists isotropic places
-- statement:
--   The Place Iso construction uses the exists isotropic places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicPlaces.lean#L27-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicPlaces.lean#L27-L63

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_0a.hex_d7.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Anisotropic
import Definitions.hex_5f.hex_29.Def_GroundTheory_GlobalFields_IdeleGroups_UnitBound
import Definitions.hex_e0.hex_ad.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtA
import Definitions.hex_f3.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSetUnitaryHermitianRealStatement
import Definitions.hex_e9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactSpecialUnitarySupportedAtPlacesStatement
import Definitions.hex_01.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalVectorIsotropicNondegeneratePlanesStatement
import Definitions.hex_d2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormSolutionAdelicFromArchimedeanStatement
import Definitions.hex_39.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentAdelicNormEqOfLocalNormEqStatement
import Definitions.hex_2f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicPlaces
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open GlobalTheory GlobalTheory.PlaceIso

theorem GlobalTheory.PlaceIso.exists_isotropic_places : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), 2 ≤ M → IsHermND σ J → ∀ (S₁ : Finset (InfinitePlace F)) (S₂ : Finset (HeightOneSpectrum (𝓞 F))) (ε : AF F), IsPlacesIdem S₁ S₂ ε → ¬ IsCompact (SUSupp σ J ε) → ∃ (S₁' : Finset (InfinitePlace F)) (S₂' : Finset (HeightOneSpectrum (𝓞 F))) (ε' : AF F), S₁' ⊆ S₁ ∧ S₂' ⊆ S₂ ∧ (S₁'.Nonempty ∨ S₂'.Nonempty) ∧ IsPlacesIdem S₁' S₂' ε' ∧ ∀ x y : Fin M → E, hE σ J x x ≠ 0 → hE σ J y y ≠ 0 → ∃ z : Fin M → E, hE σ J z z ≠ 0 ∧ (hE σ J (z - (hE σ J x z / hE σ J x x) • x) (z - (hE σ J x z / hE σ J x x) • x) ≠ 0 ∧ ∃ t : AF F ⊗[F] E, algebraMap (AF F) (AF F ⊗[F] E) ε' * (t * sigR (AF F) σ t + inclR (AF F) (hE σ J x x / hE σ J (z - (hE σ J x z / hE σ J x x) • x) (z - (hE σ J x z / hE σ J x x) • x))) = 0) ∧ (hE σ J (y - (hE σ J z y / hE σ J z z) • z) (y - (hE σ J z y / hE σ J z z) • z) ≠ 0 ∧ ∃ t : AF F ⊗[F] E, algebraMap (AF F) (AF F ⊗[F] E) ε' * (t * sigR (AF F) σ t + inclR (AF F) (hE σ J z z / hE σ J (y - (hE σ J z y / hE σ J z z) • z) (y - (hE σ J z y / hE σ J z z) • z))) = 0) := by sorry
