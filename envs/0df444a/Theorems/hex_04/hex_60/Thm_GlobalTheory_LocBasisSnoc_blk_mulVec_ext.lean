-- Prove2me | Theorems.hex_04.hex_60.Thm_GlobalTheory_LocBasisSnoc_blk_mulVec_ext
-- name    : GlobalTheory.LocBasisSnoc.blk_mulVec_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:04:21.710207+00:00
-- url     : https://prove2.me/theorems/04604b37-65bb-5513-bae3-039b7314dc8a
-- title:
--   Loc Basis Snoc: blk mul Vec ext
-- statement:
--   The Loc Basis Snoc construction uses the blk mul Vec ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLocalBasisSnocOfLocalBasis.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLocalBasisSnocOfLocalBasis.lean#L26-L27

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_8c.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalBasisSnocOfLocalBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
noncomputable section
open GlobalTheory GlobalTheory.LocBasisSnoc
variable {E : Type} [Field E] {n : ℕ}

theorem GlobalTheory.LocBasisSnoc.blk_mulVec_ext {P Q : Matrix (Fin (n + 1)) (Fin (n + 1)) E} (h : ∀ x, P *ᵥ x = Q *ᵥ x) : P = Q := by sorry
