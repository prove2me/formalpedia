-- Prove2me | Theorems.hex_22.hex_d7.Thm_Formalism_L2_Col_hlat_mu_le_muMax
-- name    : Formalism.L2.Col.hlat_mu_le_muMax
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:14:11.914252+00:00
-- url     : https://prove2.me/theorems/22d7d657-7a4d-514f-9df9-700d3ac82f69
-- title:
--   Col: hlat mu le mu Max
-- statement:
--   The Col construction uses the hlat mu le mu Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzColLatOneLattice.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzColLatOneLattice.lean#L63-L68

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality

theorem Formalism.L2.Col.hlat_mu_le_muMax {K : Type} [Field K] [NumberField K] [StarRing K] (A : HLat K) (hX : FrameOK A) (hL : A.L.FG)
    (hne : A.L ≠ ⊥) : A.mu ≤ A.muMax := by sorry
