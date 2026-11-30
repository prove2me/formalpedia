-- Prove2me | Theorems.hex_08.hex_90.Thm_LateralTheory_KummerTheory_ExIsoPf_cok_part
-- name    : LateralTheory.KummerTheory.ExIsoPf.cok_part
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:09.973573+00:00
-- url     : https://prove2.me/theorems/08906001-9c54-5f6f-897c-b435e0fef1f1
-- title:
--   Ex Iso Pf: cok part
-- statement:
--   The Ex Iso Pf construction uses the cok part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExIsoPf.lean#L80-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExIsoPf.lean#L80-L104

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

theorem LateralTheory.KummerTheory.ExIsoPf.cok_part (hD : Dict) (hL : LhSec) (q : ℕ) {X S : Scheme.{0}} (p : X ⟶ S) (i : ℤ) (r : ℕ → ℕ)
    (c : ∀ a : ℕ, Fin (r a) → Ht q (sch.obj X) a i)
    (γ : ∀ a : ℕ, Fin (r a) → Sec ((res _ (tw q i)).X (a : ℤ)) X) (hγ : ∀ a s, IsCls (c a s) (γ a s)) (M N : ℕ) (j : ℤ)
    (U : Over S) (h1 : ConeEx M (mu q i) p γ N (j + 1) U) (b0 : Ht q (sch.obj (pullback p U.hom)) (j + 1) i) :
    ∃ y, lh q p U.hom i r c M (j + 1) y = N • b0 := by sorry
