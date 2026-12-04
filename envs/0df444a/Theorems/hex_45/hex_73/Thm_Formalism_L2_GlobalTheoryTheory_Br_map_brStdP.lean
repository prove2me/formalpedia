-- Prove2me | Theorems.hex_45.hex_73.Thm_Formalism_L2_GlobalTheoryTheory_Br_map_brStdP
-- name    : Formalism.L2.GlobalTheoryTheory.Br.map_brStdP
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:25:00.735503+00:00
-- url     : https://prove2.me/theorems/45732f6a-e4b3-5fc6-8833-ec171529f54d
-- title:
--   Br: map br Std P
-- statement:
--   The Br construction uses the map br Std P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/MapBrTenL.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/MapBrTenL.lean#L13-L18

import Definitions.hex_fc.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormOneOfPow
import Definitions.hex_5d.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MapBrTenL
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix
variable {K K' : Type} [Field K] [Field K'] [CharZero K] [CharZero K'] (j : K →+* K') {ι : Type} [Fintype ι] {N n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.map_brStdP (hN : N = n + 1) (lam : ι → DomWeight N) (sg : ι → DomWeight n) (F : Formalism.L2.DIV.Pol K ι N) :
    map j (Formalism.L2.Col.Br.brStdP hN lam sg F : Formalism.L2.DIV.Pol K ι n) =
      (Formalism.L2.Col.Br.brStdP hN lam sg (map j F) : Formalism.L2.DIV.Pol K' ι n) := by sorry
