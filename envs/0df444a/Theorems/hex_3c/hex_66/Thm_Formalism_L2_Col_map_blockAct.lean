-- Prove2me | Theorems.hex_3c.hex_66.Thm_Formalism_L2_Col_map_blockAct
-- name    : Formalism.L2.Col.map_blockAct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:59:38.437937+00:00
-- url     : https://prove2.me/theorems/3c6642d8-9c7c-4e0b-980c-383ab7e68c16
-- title:
--   Col: map block Act
-- statement:
--   The Col construction uses the map block Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L83-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L83-L93

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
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
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.map_blockAct {K : Type} [Field K] (s : K →+* ℂ) (g : ι → Matrix (Fin n) (Fin n) K)
    (P : MvPolynomial (ι × Fin n × Fin n) K) :
    MvPolynomial.map s (blockAct K g P) = blockAct ℂ (fun τ => (g τ).map s) (MvPolynomial.map s P) := by sorry
