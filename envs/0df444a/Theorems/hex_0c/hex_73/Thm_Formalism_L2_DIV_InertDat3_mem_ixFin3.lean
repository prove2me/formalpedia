-- Prove2me | Theorems.hex_0c.hex_73.Thm_Formalism_L2_DIV_InertDat3_mem_ixFin3
-- name    : Formalism.L2.DIV.InertDat3.mem_ixFin3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:17:24.970512+00:00
-- url     : https://prove2.me/theorems/0c73745f-b397-55ca-96a3-775d895e3665
-- title:
--   Inert Dat3: mem ix Fin3
-- statement:
--   The Inert Dat3 construction uses the mem ix Fin3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L151-L154

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.InertDat3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty : Type}
  {B : BlockDat K G Pl0} (D : InertDat3 B I0 Ty) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms)

theorem Formalism.L2.DIV.InertDat3.mem_ixFin3 (hc : Col.PairComm D.opAll) (X : Finset (G → K)) (p : Typ3 K Pl0 I0 Ty) :
    p ∈ D.ixFin3 X ↔ p ∈ D.resSet3 X := by sorry
