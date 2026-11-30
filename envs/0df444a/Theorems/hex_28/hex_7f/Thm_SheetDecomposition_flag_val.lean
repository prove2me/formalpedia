-- Prove2me | Theorems.hex_28.hex_7f.Thm_SheetDecomposition_flag_val
-- name    : SheetDecomposition.flag_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:27:10.343994+00:00
-- url     : https://prove2.me/theorems/287f7eff-6469-5a6c-9154-75de51fbeece
-- title:
--   Sheet Decomposition: flag val
-- statement:
--   The Sheet Decomposition construction uses the flag val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkB.lean#L244-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkB.lean#L244-L346

import Definitions.hex_e4.hex_8c.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkA
import Definitions.hex_e0.hex_89.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkB
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open GlobalTheory.CompanionTheory.Ar Matrix
variable {Ω₀ Ω Ω₃ V : Type} [Field Ω₀] [Field Ω] [Field Ω₃] [AddCommGroup V] [Module Ω V] {r : ℕ}

theorem SheetDecomposition.flag_val (fn : Ω₀ →+* Ω) (i : Ω →+* Ω₃) (c b₀ : Fin r → V) (u : Matrix (Fin r) (Fin r) Ω) (hc : LinearIndependent Ω c)
    (h₀ : LinearIndependent Ω b₀) (hf : ∀ n, flagStep Ω b₀ n = flagStep Ω (fun m' => ∑ l, u l m' • c l) n) :
    ∃ β : Fin r → Ω, (∀ m, β m ≠ 0) ∧ ∀ (O : ValuationSubring Ω₃) (R : Subring Ω) (A : Set (Fin r → Ω₀)) (bb : Fin r → V),
      (∀ a ∈ R, i a ∈ O) → (∀ a, i (fn a) ∈ O) → LinearIndependent Ω bb → (∀ n, flagStep Ω bb n = flagStep Ω b₀ n) →
      Submodule.span R (Set.range bb) = Submodule.span R {w | ∃ a ∈ A, w = ∑ m, fn (a m) • c m} →
      ∃ t : Fin r → Ω, (∀ m : Fin r, bb m - t m • b₀ m ∈ flagStep Ω b₀ m) ∧ ∀ m : Fin r,
        (∏ m' ∈ Finset.Iic m, O.valuation (i (t m'))) * (Finset.univ.sup fun I : Fin (m + 1) → Fin r =>
          O.valuation (Matrix.of fun a b : Fin (m + 1) => u.map i (I a) (Fin.castLE m.2 b)).det) =
        O.valuation (i (∏ m' ∈ Finset.Iic m, β m')) := by sorry
