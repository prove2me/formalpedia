-- Prove2me | Theorems.hex_24.hex_76.Thm_Formalism_L2_Col_autLcm_eq_lcm
-- name    : Formalism.L2.Col.autLcm_eq_lcm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:09:18.655534+00:00
-- url     : https://prove2.me/theorems/247620e0-e39a-52ff-bb99-c62f3b722956
-- title:
--   Col: aut Lcm eq lcm
-- statement:
--   The Col construction uses the aut Lcm eq lcm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DGamAut.lean#L68-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DGamAut.lean#L68-L84

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ)
variable {E n}

theorem Formalism.L2.Col.autLcm_eq_lcm (hE : PosStar E) [Fintype (UniCl E n)] :
    autLcm E n = Finset.univ.lcm fun c : UniCl E n => Nat.card (autU E n (Quotient.out c)) := by sorry
