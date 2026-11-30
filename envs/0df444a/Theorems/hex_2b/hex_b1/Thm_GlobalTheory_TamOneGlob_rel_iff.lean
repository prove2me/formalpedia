-- Prove2me | Theorems.hex_2b.hex_b1.Thm_GlobalTheory_TamOneGlob_rel_iff
-- name    : GlobalTheory.TamOneGlob.rel_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:00:13.757247+00:00
-- url     : https://prove2.me/theorems/2bb1298a-1d9e-59e1-ba2d-b8746e8aa2e7
-- title:
--   Tam One Glob: rel iff
-- statement:
--   The Tam One Glob construction uses the rel iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCountEqCardCongruenceQuotient.lean#L95-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCountEqCardCongruenceQuotient.lean#L95-L134

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCountEqCardCongruenceQuotient
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOneGlob
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.TamOneGlob.rel_iff {Λ : Submodule (𝓞 E) (Fin n → E)} (hΛ : Λ.FG) (v : HeightOneSpectrum (𝓞 F)) (k : ℕ)
    {a b : GAd σ J} (ha : a ∈ levelOpen σ J Λ) (hb : b ∈ levelOpen σ J Λ) :
    (∀ y ∈ latHat F E (Λ : Set (Fin n → E)), (finMat σ J a - finMat σ J b) *ᵥ y ∈
        latHat F E ((((v.asIdeal ^ k).map (algebraMap (𝓞 F) (𝓞 E))) • Λ : Submodule (𝓞 E) (Fin n → E)) :
          Set (Fin n → E))) ↔
      ∀ z ∈ latLoc F Λ v,
        (((matHom _ σ J (proj σ J v a) : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) -
          ((matHom _ σ J (proj σ J v b) : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) *ᵥ z ∈
          latLoc F (((v.asIdeal ^ k).map (algebraMap (𝓞 F) (𝓞 E))) • Λ) v := by sorry
