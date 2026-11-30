-- Prove2me | Theorems.hex_45.hex_7e.Thm_LateralTheory_KummerTheory_ExIsoPf_ker_part
-- name    : LateralTheory.KummerTheory.ExIsoPf.ker_part
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:10.585049+00:00
-- url     : https://prove2.me/theorems/457e9bf0-5cc9-5054-b153-c6f7674fe29a
-- title:
--   Ex Iso Pf: ker part
-- statement:
--   The Ex Iso Pf construction uses the ker part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExIsoPf.lean#L26-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExIsoPf.lean#L26-L52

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

theorem LateralTheory.KummerTheory.ExIsoPf.ker_part (hD : Dict) (hL : LhSec) (q : ℕ) {X S : Scheme.{0}} (p : X ⟶ S) (i : ℤ) (r : ℕ → ℕ)
    (c : ∀ a : ℕ, Fin (r a) → Ht q (sch.obj X) a i)
    (γ : ∀ a : ℕ, Fin (r a) → Sec ((res _ (tw q i)).X (a : ℤ)) X) (hγ : ∀ a s, IsCls (c a s) (γ a s)) (M N : ℕ) (j : ℤ)
    (U : Over S) (h0 : ConeEx M (mu q i) p γ N j U) (y : ∀ a : Fin (M + 1), Fin (r a) → Ht q (sch.obj U.left) ((j + 1) - ((a : ℕ) : ℤ)) 0)
    (hy : lh q p U.hom i r c M (j + 1) y = 0) : N • y = 0 := by sorry
