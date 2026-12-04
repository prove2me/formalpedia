-- Prove2me | Theorems.hex_3e.hex_de.Thm_Formalism_L2_DIV_InertDat3_inert_part_eq_comap
-- name    : Formalism.L2.DIV.InertDat3.inert_part_eq_comap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:17:17.830216+00:00
-- url     : https://prove2.me/theorems/3ede96e5-73fd-59dc-a533-6b8ac1e0ad79
-- title:
--   Inert Dat3: inert part eq comap
-- statement:
--   The Inert Dat3 construction uses the inert part eq comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L77-L80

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

theorem Formalism.L2.DIV.InertDat3.inert_part_eq_comap (p : Typ3 K Pl0 I0 Ty) : D.part3 ℓ Z p = (D.inertTypeEigenspaceSum p).comap (B.toF ℓ Z) := by sorry
