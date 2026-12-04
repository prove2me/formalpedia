-- Prove2me | Theorems.hex_2a.hex_3b.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_range
-- name    : Formalism.IndefR.CxPass.BlockMetrics.blk_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:35:17.063265+00:00
-- url     : https://prove2.me/theorems/2a3bc7d0-312e-5945-9682-4fd730e62f56
-- title:
--   Block Metrics: blk range
-- statement:
--   The Block Metrics construction uses the blk range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L419-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L419-L426

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}

theorem Formalism.IndefR.CxPass.BlockMetrics.blk_range (B : BlockDat K G Pl0) (ℓ ℓ' : Lvl K G) (Z : Submodule K B.S.Forms)
    (hZ : ∀ g, Z ≤ Z.comap (B.r g)) (T : Matrix (Fin (B.nV ℓ')) (Fin (B.nV ℓ)) K) (a : MonoidAlgebra K G)
    (hT : B.vE ℓ' * T = B.S.gaMat B.r a * B.vE ℓ) : ∃ W, T * B.zE ℓ Z = B.zE ℓ' Z * W := by sorry
