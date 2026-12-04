-- Prove2me | Theorems.hex_19.hex_44.Thm_P2M_GlobalTheory_BranchBlock_isBlock_of_mulVec__672550a897d0
-- name    : P2M_GlobalTheory_BranchBlock_isBlock_of_mulVec__672550a897d0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:27.914268+00:00
-- url     : https://prove2.me/theorems/19449b35-5300-531c-a294-743f664d4051
-- title:
--   P2 M Global Theory Branch Block is Block of mul Vec  672550a897d0: P2 M Global Theory Branch Block is Block of mul Vec  672550a897d0
-- statement:
--   The P2 M Global Theory Branch Block is Block of mul Vec  672550a897d0 construction uses the P2 M Global Theory Branch Block is Block of mul Vec  672550a897d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RhoVrBrAtEqBrStd.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RhoVrBrAtEqBrStd.lean#L14-L33

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_2a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RhoVrBrAtEqBrStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BranchBlock
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix

theorem P2M_GlobalTheory_BranchBlock_isBlock_of_mulVec__672550a897d0 {E : Type} [Field E] {N n : ℕ} (hN : N = n + 1) {A' : Matrix (Fin N) (Fin N) E}
    {A : Matrix (Fin n) (Fin n) E} {c : E} (h1 : ∀ x, iniH hN (A' *ᵥ x) = A *ᵥ iniH hN x)
    (h2 : ∀ x, (A' *ᵥ x) (Br.iL hN) = c * x (Br.iL hN)) : BranchFormula.IsBlock hN A' A c := by sorry

alias «GlobalTheory».«BranchBlock».«isBlock_of_mulVec'» := P2M_GlobalTheory_BranchBlock_isBlock_of_mulVec__672550a897d0
