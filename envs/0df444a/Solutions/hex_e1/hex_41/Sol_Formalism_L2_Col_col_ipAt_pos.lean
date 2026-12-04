-- Prove2me | solution 1 for Formalism.L2.Col.col_ipAt_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:47:49.10254+00:00
-- url     : https://prove2.me/submissions/9c15770e-0dfc-4c72-abcc-12c2af69b36b

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_cb.hex_8a.Thm_Formalism_L2_Col_GSD_ipEmb_pos
import Theorems.hex_82.hex_e9.Thm_Formalism_L2_Col_col_gram_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
open ComplexOrder
variable {X : Fields}
variable {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (u : Pr.Word) (j : ℕ) (v : InfinitePlace X.K) {φ : ColV W Ch u j} (hφ : φ ≠ 0) :
    0 < (colGSD W Ch u j).ipAt (colOk W Ch hX u j) v φ φ := by
  exact (colGSD W Ch u j).ipEmb_pos (colOk W Ch hX u j) v.embedding (col_gram_pos W Ch u j v.embedding) hφ
end Formalism.L2.Col
