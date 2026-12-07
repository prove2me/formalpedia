-- Prove2me | Theorems.hex_27.hex_f3.Thm_UpperTheory_hasLocalLanglands_of_isLocalArtin_of_CMDatum
-- name    : UpperTheory.hasLocalLanglands_of_isLocalArtin_of_CMDatum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:39:29.871862+00:00
-- url     : https://prove2.me/theorems/27f37371-8d1a-5c07-bd96-4de9d2708814
-- title:
--   Upper Theory: has Local Langlands of is Local Artin of CMDatum
-- statement:
--   The Upper Theory construction uses the has Local Langlands of is Local Artin of CMDatum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/HasLocalLanglandsOfIsLocalArtinOfCMDatum.lean#L36-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/HasLocalLanglandsOfIsLocalArtinOfCMDatum.lean#L36-L92

import Definitions.hex_ff.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaWDDefs
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIsCrysAndJumpEqZero
import Definitions.hex_dd.hex_7c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ConclusionFinite_37c661364ca0e793
import Definitions.hex_50.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddPrimeGtTwoBounds
import Definitions.hex_31.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormEqOfSamePlace
import Definitions.hex_99.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceEqOfContEmbCompEq
import Definitions.hex_4b.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_HasLocalLanglandsOfIsLocalArtinOfCMDatum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.LocLanglands GlobalTheory.Published UpperTheory.V.W

theorem UpperTheory.hasLocalLanglands_of_isLocalArtin_of_CMDatum :
    HeckeLAdicCharacter → HeckeLAdicCharacterDeRham → AlgebraicCharacterWD → DeRhamPotSemistable → ∀ {M Ω : Type} [Field M] [NumberField M] [IsCMField M] [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] {l : ℕ} [Fact l.Prime] {A : ValuationSubring Ω} {u : Plc M} (h : IsPlaceOver A u) {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l M Ω (Dec (F := M) A) O) (hj : GlobalTheory.Pst.Induces Bw) (ι : Qbar l ≃+* ℂ) (δ : M) (d : ℚ_[l]), δ ≠ 0 → Bw.j (algebraMap M Ω δ) = algebraMap ℚ_[l] (Om l) d → (∀ φ : M →+* ℂ, starRingEnd ℂ (φ δ) = -φ δ) → ∀ (wt : Emb l u → ℤ) (a : Weil h →* (u.adicCompletion M)ˣ), IsLocalArtin h a → UpperTheory.V.Loc.HasLT h Bw hj ι wt a := by sorry
