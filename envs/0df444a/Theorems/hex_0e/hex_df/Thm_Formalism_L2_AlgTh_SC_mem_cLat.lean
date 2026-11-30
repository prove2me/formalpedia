-- Prove2me | Theorems.hex_0e.hex_df.Thm_Formalism_L2_AlgTh_SC_mem_cLat
-- name    : Formalism.L2.AlgTh.SC.mem_cLat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:32:45.947356+00:00
-- url     : https://prove2.me/theorems/0edfcb07-04ac-4ca7-a1a4-6d002f7ab54e
-- title:
--   SC: mem c Lat
-- statement:
--   The SC construction uses the mem c Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/ScalarConst.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/ScalarConst.lean#L15-L17

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_0d.hex_bd.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ScalarConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H
open Formalism.L2.AlgTh.SC
variable {n : Type} [Fintype n]

theorem Formalism.L2.AlgTh.SC.mem_cLat {c : ℂ} {Λ : AddSubgroup (n → ℂ)} {y : n → ℂ} :
    y ∈ cLat c Λ ↔ ∃ x ∈ Λ, c • x = y := by sorry
