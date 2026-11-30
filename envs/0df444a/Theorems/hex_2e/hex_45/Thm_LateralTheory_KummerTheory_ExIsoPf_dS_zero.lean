-- Prove2me | Theorems.hex_2e.hex_45.Thm_LateralTheory_KummerTheory_ExIsoPf_dS_zero
-- name    : LateralTheory.KummerTheory.ExIsoPf.dS_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:51.580705+00:00
-- url     : https://prove2.me/theorems/2e4572a1-0612-49d3-bcdb-e5daaa80dfd8
-- title:
--   Ex Iso Pf: d S zero
-- statement:
--   The Ex Iso Pf construction uses the d S zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExIsoPf.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExIsoPf.lean#L64-L66

import Definitions.hex_9c.hex_e6.Def_Development_EtaleCohomology_KummerTheory_LHCutGlue
import Definitions.hex_a4.hex_29.Def_Development_EtaleCohomology_KummerTheory_ExIsoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ExIsoPf
variable {Λ : Type} [CommRing Λ]
variable {I J K : Cx Λ} {X S : Scheme.{0}} {r : ℕ → ℕ} {M : ℕ} (μ : Pair I J K) (p : X ⟶ S)
  (γ : ∀ a : ℕ, Fin (r a) → Sec (I.X (a : ℤ)) X)

theorem LateralTheory.KummerTheory.ExIsoPf.dS_zero (n m : ℤ) (U : Scheme.{0}) : dS n m (0 : FinalTheorems J r M n U) = 0 := by sorry
