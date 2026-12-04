-- Prove2me | Theorems.hex_3d.hex_af.Thm_Formalism_L2_Col_GSD_ipAt_extZ
-- name    : Formalism.L2.Col.GSD.ipAt_extZ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:16:21.887325+00:00
-- url     : https://prove2.me/theorems/3daffaf0-8715-5365-a523-dc568d2e8210
-- title:
--   GSD: ip At ext Z
-- statement:
--   The GSD construction uses the ip At ext Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzoPairAtZeroRight.lean#L151-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzoPairAtZeroRight.lean#L151-L165

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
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
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (h : S.Ok) (hf : S.Free)
open Classical

theorem Formalism.L2.Col.GSD.ipAt_extZ (v : InfinitePlace K) (c c' : S.Cl) (x y : S.V) :
    S.ipAt h v (S.extZ h hf c x) (S.extZ h hf c' y) = if c = c' then S.pairAt v x y else 0 := by sorry
