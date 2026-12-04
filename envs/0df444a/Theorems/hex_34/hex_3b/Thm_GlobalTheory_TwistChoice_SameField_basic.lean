-- Prove2me | Theorems.hex_34.hex_3b.Thm_GlobalTheory_TwistChoice_SameField_basic
-- name    : GlobalTheory.TwistChoice.SameField.basic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:41:41.163148+00:00
-- url     : https://prove2.me/theorems/343b2391-1a81-5fb5-83c7-24ea7f2ad1a3
-- title:
--   Same Field: basic
-- statement:
--   The Same Field construction uses the basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNeSame.lean#L16-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNeSame.lean#L16-L65

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_69.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDataAgreeAcrossCoefficients
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem GlobalTheory.TwistChoice.SameField.basic {D D' : D7} (h : SameField D D') (h1 : SameGalois D.nd D'.nd) (h2 : TwistDataAgreeAcrossCoefficients D.ntw D'.ntw) :
    D.what₂.places.Pl = D'.what₂.places.Pl ∧ (IsGalois ℚ ↥D.LL0 → IsGalois ℚ ↥D'.LL0) ∧
    (∃ φ : ↥D.LL0 ≃+* ↥D'.LL0, ∀ (i : D.ntw.Tw) (i' : D'.ntw.Tw), HEq i i' → ∀ b x,
      HEq (sideEmb i b x) (sideEmb i' b (φ x))) ∧
    (∀ (ψ : D.what₂.places.Pl → (G D.host.E D.nd.Om →* (D.what₂.LL)ˣ))
      (ψ' : D'.what₂.places.Pl → (G D'.host.E D'.nd.Om →* (D'.what₂.LL)ˣ)), HEq ψ ψ' →
      ((∀ w, ψ (D.what₂.places.conj w) = ψ w) → ∀ w, ψ' (D'.what₂.places.conj w) = ψ' w) ∧
      ∀ w w', HEq w w' → HEq (ψ w) (ψ' w') ∧ (ψ w = 1 → ψ' w' = 1)) ∧
    ∀ (w : D.what₂.places.Pl) (w' : D'.what₂.places.Pl), HEq w w' →
      HEq (D.what₂.places.conj w) (D'.what₂.places.conj w') ∧
      (∀ (i : D.ntw.Tw) (i' : D'.ntw.Tw), HEq i i' → ∀ b, ReadsAt i b w ↔ ReadsAt i' b w') ∧
      ∀ (p : TwPack D) (p' : TwPack D'), HEq p p' → ∀ (b : Bool) (ψ : G D.host.E D.nd.Om →* (D.what₂.LL)ˣ)
        (ψ' : G D'.host.E D'.nd.Om →* (D'.what₂.LL)ˣ), HEq ψ ψ' →
        (∃ ρ : Reading p.1 p.2.2.1 b w, ∀ g, ρ.emb ((ψ g : (D.what₂.LL)ˣ) : D.what₂.LL) = algebraMap ρ.Oe (FractionRing ρ.Oe)
          (algebraMap (D.ntw.Ok p.1 p.2.2.1) ρ.Oe
            ((BlochKatoReduction.Gen.psiAt b p.2.2.2 (D.ntw.art p.1 p.2.1 g) : (D.ntw.Ok p.1 p.2.2.1)ˣ) : D.ntw.Ok p.1 p.2.2.1))) →
        ∃ ρ : Reading p'.1 p'.2.2.1 b w', ∀ g, ρ.emb ((ψ' g : (D'.what₂.LL)ˣ) : D'.what₂.LL) = algebraMap ρ.Oe (FractionRing ρ.Oe)
          (algebraMap (D'.ntw.Ok p'.1 p'.2.2.1) ρ.Oe
            ((BlochKatoReduction.Gen.psiAt b p'.2.2.2 (D'.ntw.art p'.1 p'.2.1 g) : (D'.ntw.Ok p'.1 p'.2.2.1)ˣ) : D'.ntw.Ok p'.1 p'.2.2.1)) := by sorry
