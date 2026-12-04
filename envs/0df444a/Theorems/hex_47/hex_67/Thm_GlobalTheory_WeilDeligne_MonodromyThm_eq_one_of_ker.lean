-- Prove2me | Theorems.hex_47.hex_67.Thm_GlobalTheory_WeilDeligne_MonodromyThm_eq_one_of_ker
-- name    : GlobalTheory.WeilDeligne.MonodromyThm.eq_one_of_ker
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:59:24.446247+00:00
-- url     : https://prove2.me/theorems/476732f4-91f4-5958-9856-51657ac5c12c
-- title:
--   Monodromy Thm: eq one of ker
-- statement:
--   The Monodromy Thm construction uses the eq one of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L282-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L282-L293

import Mathlib
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
open GlobalTheory.WeilDeligne.MonodromyThm
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {r : G E Ω →* GL n (Qbar l)}

theorem GlobalTheory.WeilDeligne.MonodromyThm.eq_one_of_ker (h : IsPlaceOver A w) (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal)
    {t : Ine (F := E) A →* Multiplicative ℤ_[l]} (ht : IsTameChar t)
    (hr : Continuous fun g => (r g : Matrix n n (Qbar l))) {σ : Ine (F := E) A} (hσ : t σ = 1)
    (h1 : ∀ i j, ‖((r σ : Matrix n n (Qbar l)) - 1) i j‖ < 1) : r σ = 1 := by sorry
