-- Prove2me | solution 1 for Formalism.L2.Col.blockSumOver_eq_blockSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:04:54.903758+00:00
-- url     : https://prove2.me/submissions/c9b3ad72-bb86-40ba-b065-344101a37965

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_4a.hex_50.Thm_Formalism_L2_Col_eigSumOver_eq_eigSum
import Theorems.hex_07.hex_17.Thm_Formalism_L2_Col_hasBlocks_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {K V Pl : Type} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.L2.Col
theorem _root_.solution [FiniteDimensional K V] (L : Type) [Field L] [Algebra K L] (n : ℕ)
    (q : Pl → ℕ) (t : ℕ) (bl : List (Pl → K)) {op : Pl × ℕ → End K V} (hc : PairComm op)
    (hs : SplitOver op) : blockSumOver L n q t bl op = blockSum n q t bl op := by
  rw [blockSumOver, eigSumOver_eq_eigSum hc hs, blockSum]
  exact eigSum_congr fun x _ => hasBlocks_map (algebraMap K L) n q t bl x
end Formalism.L2.Col
