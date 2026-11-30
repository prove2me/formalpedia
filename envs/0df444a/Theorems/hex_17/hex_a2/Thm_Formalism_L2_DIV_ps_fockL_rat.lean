-- Prove2me | Theorems.hex_17.hex_a2.Thm_Formalism_L2_DIV_ps_fockL_rat
-- name    : Formalism.L2.DIV.ps_fockL_rat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:43:14.986637+00:00
-- url     : https://prove2.me/theorems/17a2e51b-cbcd-56a4-9a89-1f93c4f0fc4c
-- title:
--   DIV: ps fock L rat
-- statement:
--   The DIV construction uses the ps fock L rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairingNondegenerateHolds.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairingNondegenerateHolds.lean#L121-L126

import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions

theorem Formalism.L2.DIV.ps_fockL_rat {σ : Type} (f g : MvPolynomial σ ℚ) : fockL f g = Formalism.GradedWeylDivisibility.fockQ f g := by sorry
