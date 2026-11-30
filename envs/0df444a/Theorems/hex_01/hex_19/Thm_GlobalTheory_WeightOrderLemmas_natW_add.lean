-- Prove2me | Theorems.hex_01.hex_19.Thm_GlobalTheory_WeightOrderLemmas_natW_add
-- name    : GlobalTheory.WeightOrderLemmas.natW_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:29:00.659573+00:00
-- url     : https://prove2.me/theorems/01191cf0-7e0c-421c-b87a-109983db5357
-- title:
--   Weight Order Lemmas: nat W add
-- statement:
--   The Weight Order Lemmas construction uses the nat W add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1957-L1964
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1957-L1964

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

theorem GlobalTheory.WeightOrderLemmas.natW_add (h : Dw.p + Dw.q ≤ n) {a : (E →+* ℂ) × ℕ → ℕ} {s : Ix → ℤ} {lam : Ix → DomWeight n}
    (hw : WtIs Dw pl a s lam) (t : Ix) (k : Fin n) :
    (lam t).natW k + ((degC Dw pl a t : ℤ) + (lam t).detShift - s t).toNat = mu h (aa Dw pl a) t k := by sorry
