-- Prove2me | Theorems.hex_1d.hex_c1.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_lemB
-- name    : PositivityTheory.RgUd.TP.Nil.Fib2.lemB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:51:32.578451+00:00
-- url     : https://prove2.me/theorems/1dc1b062-e910-502d-b75e-6491cfc3f271
-- title:
--   Fib2: lem B
-- statement:
--   The Fib2 construction uses the lem B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/LocallyConstantCosets/FibreQuotientHolds.lean#L16-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/LocallyConstantCosets/FibreQuotientHolds.lean#L16-L56

import Definitions.hex_c0.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_ExistsLiftOfLatticeAverage
import Definitions.hex_0b.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_Imports
import Definitions.hex_f0.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_FibreQuotientHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}

theorem PositivityTheory.RgUd.TP.Nil.Fib2.lemB (hZ : CR Z) {ζ : (Sp k n → ℂ) →ₗ[ℂ] ℂ} (hg : Good Z ζ) {L : AddSubgroup (Matrix (Fin n) (Fin n) k)}
    (hL : IsLat Z L) {t : kˣ} (ht : nabs k t < 1)
    (h0 : ∀ h ∈ supportedIn (UU : Set (Sp k n)), ∀ f ∈ supportedIn (UU : Set (Sp k n)),
      (∀ p ∈ OO Z, f p = psi Z (L : Set (Matrix (Fin n) (Fin n) k)) h p) → ζ f = 0) :
    ∀ F ∈ supportedIn (UU : Set (Sp k n)), ζ F = 0 := by sorry
