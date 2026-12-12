-- Prove2me | Theorems.hex_3d.hex_d0.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_sep_left
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.LV.sep_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:00:12.323863+00:00
-- url     : https://prove2.me/theorems/3dd0c051-3523-5aff-b5c0-924a58446227
-- title:
--   LV: sep left
-- statement:
--   The LV construction uses the sep left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/TypeBOfMemTypSp.lean#L68-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/TypeBOfMemTypSp.lean#L68-L88

import Definitions.hex_42.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_TensorSpanEqPairSpace
import Definitions.hex_a0.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_TypeBOfMemTypSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.LV
open PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.LV.sep_left {X Y V : Type} [AddCommGroup V] [Module ℂ V] (j : V →ₗ[ℂ] (X → ℂ)) (hj : Function.Injective j)
    (A : Submodule ℂ V) {n : ℕ} (f : Fin n → V) (g : Fin n → Y → ℂ)
    (hs : ∀ y, ∃ χ ∈ A, j χ = fun x => ∑ i, j (f i) x * g i y) :
    ∃ f' : Fin n → V, (∀ i, f' i ∈ A) ∧ ∀ x y, ∑ i, j (f i) x * g i y = ∑ i, j (f' i) x * g i y := by sorry
