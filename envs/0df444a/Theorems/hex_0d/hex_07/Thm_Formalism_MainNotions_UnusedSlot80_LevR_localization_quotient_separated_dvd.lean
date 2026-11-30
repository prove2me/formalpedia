-- Prove2me | Theorems.hex_0d.hex_07.Thm_Formalism_MainNotions_UnusedSlot80_LevR_localization_quotient_separated_dvd
-- name    : Formalism.MainNotions.UnusedSlot80.LevR.localization_quotient_separated_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:44:14.059851+00:00
-- url     : https://prove2.me/theorems/0d07419e-6b0d-535f-b82d-12d78b23129d
-- title:
--   Lev R: localization quotient separated dvd
-- statement:
--   The Lev R construction uses the localization quotient separated dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L232-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L232-L283

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)

theorem Formalism.MainNotions.UnusedSlot80.LevR.localization_quotient_separated_dvd (τ : K →ₐ[Qp] LL) (P : (K →ₐ[Qp] LL) → Submodule LL (V ⊗[Qp] BdR))
    (hP : ∀ τ' e, e ∈ P τ' → ∀ c : K, mulVdR (K := K) (BdR := BdR) (V := V) (LL := LL) c e = τ' c • e)
    (hPτ : P τ = ⊥) (F : Submodule LL (V ⊗[Qp] BdR))
    (hF : ∀ f ∈ F, ∀ c : K, mulVdR (K := K) (BdR := BdR) (V := V) (LL := LL) c f = τ c • f)
    (S : Finset (K →ₐ[Qp] LL)) :
    ∀ d f e, (∀ c : K, mulVdR (K := K) (BdR := BdR) (V := V) (LL := LL) c d = τ c • d) → f ∈ F →
      e ∈ ⨆ τ' ∈ S, P τ' → d = f + e → d ∈ F := by sorry
