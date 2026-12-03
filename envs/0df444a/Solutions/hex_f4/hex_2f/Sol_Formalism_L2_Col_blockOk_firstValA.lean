-- Prove2me | solution 1 for Formalism.L2.Col.blockOk_firstValA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:02:54.096664+00:00
-- url     : https://prove2.me/submissions/d0ae7faa-2c65-4433-ba98-cdeaa2715aa4

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_c5.hex_3b.Thm_Formalism_L2_Col_firstValA_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open Polynomial
variable {L : Type} [Field L]
variable {Pl : Type}
namespace Formalism.L2.Col
theorem _root_.solution {K Pl : Type} [Field K] [CharZero K] (muV etaV : Pl → Kˣ) {q : Pl → ℕ} (r : ℕ) {t : ℕ}
    (ht : 1 ≤ t) (hq : ∀ P, q P ≠ 0) : BlockOk t [fun P => firstValA muV etaV q r P] :=
  ⟨ht, List.cons_ne_nil _ _, fun ν hν P => by
    rw [List.mem_singleton] at hν
    rw [hν]
    exact firstValA_ne_zero muV etaV r (hq P)⟩
end Formalism.L2.Col
