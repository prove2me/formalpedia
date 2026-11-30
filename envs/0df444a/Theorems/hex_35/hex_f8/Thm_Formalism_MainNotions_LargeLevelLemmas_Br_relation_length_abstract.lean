-- Prove2me | Theorems.hex_35.hex_f8.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_relation_length_abstract
-- name    : Formalism.MainNotions.LargeLevelLemmas.Br.relation_length_abstract
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:36:58.585448+00:00
-- url     : https://prove2.me/theorems/35f814da-c138-5eaa-8eb2-54a57860a164
-- title:
--   Br: relation length abstract
-- statement:
--   The Br construction uses the relation length abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L424-L488
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L424-L488

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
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
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {X X' : Type} {n : Type} [Fintype n] [DecidableEq n] {r t : ℕ}
  (A : Subalgebra O (X' → Matrix n n O)) (π' : X')
  (e : (n → FractionRing O) ≃ₗ[FractionRing O]
    ((Fin r → FractionRing O) × (Fin t → FractionRing O)))
  (ψρ : A → Matrix (Fin r) (Fin r) O) (ψχ : Fin t → A → O)
  (hint : ∀ (a : A) u, e (((a : X' → Matrix n n O) π').map (algebraMap O (FractionRing O)) *ᵥ u) =
    ((ψρ a).map (algebraMap O (FractionRing O)) *ᵥ (e u).1,
      fun c => algebraMap O (FractionRing O) (ψχ c a) * (e u).2 c))
include hint

theorem Formalism.MainNotions.LargeLevelLemmas.Br.relation_length_abstract (T : Subalgebra O (X → O)) (T' : Subalgebra O (X' → O)) (Z : Set X) (p : X' → X)
    (q : ℕ) (b : Fin q → X' → O)
    (hspan : ∀ f' ∈ T', ∃ a : Fin q → (X → O), (∀ k, a k ∈ T) ∧ f' = ∑ k, (a k ∘ p) * b k)
    (hinj : ∀ x ∉ Z, ∀ a : Fin q → O, (∀ x', p x' = x → ∑ k, a k * b k x' = 0) → a = 0)
    (hsurj : Function.Surjective ψρ) (g : ℕ)
    (hcard : ((g * (r + t) : ℕ) : Cardinal) < Cardinal.mk (IsLocalRing.ResidueField O))
    (hdet : ∀ Θ : Matrix (Fin g) (Fin g) A,
      (fun x' => (bigMat (fun a : A => (a : X' → Matrix n n O) x') Θ).det) ∈ T')
    (Rel : Submodule O (Fin g → A)) (hfg : Rel.FG)
    (hmul : ∀ a : A, ∀ θ ∈ Rel, (fun j => a * θ j) ∈ Rel)
    (hne : ∀ x', p x' ∉ Z → ∃ v : Fin g → n → FractionRing O, v ≠ 0 ∧
      ∀ θ ∈ Rel, ∑ j, ((θ j : X' → Matrix n n O) x').map (algebraMap O (FractionRing O)) *ᵥ v j = 0)
    {Qρ Qχ : Type} [AddCommGroup Qρ] [Module O Qρ] [AddCommGroup Qχ] [Module O Qχ]
    (κρ : (Fin r → KO O) →ₗ[O] Qρ) (hκρ : Function.Injective κρ)
    (actρ : Matrix (Fin r) (Fin r) O → Qρ →ₗ[O] Qρ)
    (hactρ : ∀ B v, actρ B (κρ v) = κρ (relMap O (KO O) B v))
    (Hρ : Submodule O (Fin g → Qρ))
    (hHρ : ∀ w : Fin g → Qρ, (∀ θ ∈ Rel, ∑ j, actρ (ψρ (θ j)) (w j) = 0) → w ∈ Hρ)
    (κχ : (Unit → KO O) →ₗ[O] Qχ) (hκχ : Function.Injective κχ)
    (Hχ : Fin t → Submodule O (Fin g → Qχ))
    (hHχ : ∀ c (w : Fin g → Qχ), (∀ θ ∈ Rel, ∑ j, ψχ c (θ j) • w j = 0) → w ∈ Hχ c) :
    vcc T Z (p π') ≤ Module.length O Hρ + ∑ c, Module.length O (Hχ c) := by sorry
