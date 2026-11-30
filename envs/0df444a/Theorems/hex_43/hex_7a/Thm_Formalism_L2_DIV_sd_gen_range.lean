-- Prove2me | Theorems.hex_43.hex_7a.Thm_Formalism_L2_DIV_sd_gen_range
-- name    : Formalism.L2.DIV.sd_gen_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:52:35.327538+00:00
-- url     : https://prove2.me/theorems/437a7a1c-f8e3-40d0-9a5d-62cc9cdbcf6c
-- title:
--   DIV: sd gen range
-- statement:
--   The DIV construction uses the sd gen range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/StdDual.lean#L265-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/StdDual.lean#L265-L273

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c4.hex_0d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaRoundFreeHolds
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
omit [NumberField K]

theorem Formalism.L2.DIV.sd_gen_range {κ : ι → Type} (f : ∀ τ : ι, κ τ → MvPolynomial (Fin n × Fin n) K) :
    nbGen (fun τ => Set.range (f τ)) = Set.range fun i : (∀ τ, κ τ) => ten fun τ => f τ (i τ) := by sorry
