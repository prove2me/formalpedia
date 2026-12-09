-- Prove2me | Theorems.hex_3e.hex_77.Thm_Formalism_L2_Col_twAn_sumA
-- name    : Formalism.L2.Col.twAn_sumA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:22:23.024185+00:00
-- url     : https://prove2.me/theorems/3e7757a6-c0e3-5eeb-964c-8bf82fda4365
-- title:
--   Col: tw An sum A
-- statement:
--   The Col construction uses the tw An sum A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L317-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L317-L349

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [CharZero E] [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.Col.twAn_sumA {q A B : ℕ} (hq : (q : E) ≠ 0) (G : (ι → E) → K)
    (hvan : ∀ k : ι → ℕ, (∃ f, ¬ q ∣ k f) → G (fun f => twAnPhi q (A + 1) (k f)) = 0) :
    ∑ k : ι → Fin (q ^ (A + 1 + B)), G (fun f => twAnPhi q (A + 1) (k f)) =
      ∑ k : ι → Fin (q ^ (A + B)), G (fun f => twAnPhi q A (k f)) := by sorry
