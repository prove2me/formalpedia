-- Prove2me | Theorems.hex_33.hex_c5.Thm_GlobalTheory_WeightOrderLemmas_main_field
-- name    : GlobalTheory.WeightOrderLemmas.main_field
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:20:50.41331+00:00
-- url     : https://prove2.me/theorems/33c52374-9f13-5368-b6a6-b75e5be583e7
-- title:
--   Weight Order Lemmas: main field
-- statement:
--   The Weight Order Lemmas construction uses the main field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1973-L2040
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1973-L2040

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open NumberField Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H) {n : ℕ} {Ix : Type} [Fintype Ix]
  {pl : Ix → (E →+* ℂ)} (he : IsEnum H pl)
include he
variable {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.main_field (φ : K →+* ℂ) (h : Dw.p + Dw.q ≤ n) (a : (E →+* ℂ) × ℕ → ℕ) (s : Ix → ℤ) (lam : Ix → DomWeight n)
    (ha : ∀ τ : E →+* ℂ, Antitone fun i : ℕ => a (τ, i)) (hw : WtIs Dw pl a s lam) :
    (∀ P ∈ HHa Dw.mult n K ComplexEmbedding.conjugate (InPsi H) fun τ i => a (τ, i),
      ∃ F ∈ VV K lam, cof Dw pl K n P = detFac Dw pl K a s lam * F) ∧
    (∀ F ∈ VV K lam, ∃! P : MvPolynomial (Letter (E →+* ℂ) Dw.mult n) K,
      (P ∈ HHa Dw.mult n K ComplexEmbedding.conjugate (InPsi H) fun τ i => a (τ, i)) ∧
        cof Dw pl K n P = detFac Dw pl K a s lam * F) ∧
    ∀ g : Ix → GL (Fin n) K, ∀ P ∈ HHa Dw.mult n K ComplexEmbedding.conjugate (InPsi H) fun τ i => a (τ, i),
      ∀ F ∈ VV K lam, cof Dw pl K n P = detFac Dw pl K a s lam * F →
        cof Dw pl K n (letAct Dw pl K g P) =
          (∏ t : Ix, Matrix.det (Units.val (g t)) ^ (-s t)) • (detFac Dw pl K a s lam * actP lam g F) := by sorry
