-- Prove2me | Theorems.hex_05.hex_22.Thm_WeilConjectures_PoincareDuality_TrC2_pushAdj_counit_eq_trace
-- name    : WeilConjectures.PoincareDuality.TrC2.pushAdj_counit_eq_trace
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T22:04:48.721737+00:00
-- url     : https://prove2.me/theorems/05223aaf-7002-53f7-b93f-64b7c534b2be
-- title:
--   For a finite étale map, the counit of $\pi_!\dashv\pi^*$ is the trace
-- statement:
--   Let $\pi:U'\to U$ be finite and étale. For the adjunction $\pi_*\dashv\pi^*$ obtained from $\pi_!\cong\pi_*$, the counit $\pi_*\pi^*G\to G$ at an abelian sheaf $G$ on $U_{\text{ét}}$ is the trace map of $\pi$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Duality inputs transported along a finite étale cover”; no specific literature source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_21.hex_d6.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy2
import Mathlib
import Definitions.hex_4c.hex_39.Def_WeilConjectures_PoincareDuality_FiniteEtalePush

open WeilConjectures WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FinPush WeilConjectures.PoincareDuality.ExtQ
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem WeilConjectures.PoincareDuality.TrC2.pushAdj_counit_eq_trace {U U' : Scheme.{0}} (π : U' ⟶ U) [AlgebraicGeometry.Etale π]
    [IsFinite π] (G : SmallEtaleAbelianSheaf U) :
    (pushAdj π (ShriekFin.shriekIsoPushforward π)).counit.app G = TraceFormula.Finiteness.trace π G := by sorry
