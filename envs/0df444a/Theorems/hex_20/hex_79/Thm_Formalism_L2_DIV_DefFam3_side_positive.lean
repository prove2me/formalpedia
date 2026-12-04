-- Prove2me | Theorems.hex_20.hex_79.Thm_Formalism_L2_DIV_DefFam3_side_positive
-- name    : Formalism.L2.DIV.DefFam3.side_positive
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:25:58.250969+00:00
-- url     : https://prove2.me/theorems/2079245f-ae34-5ba2-bc10-14f17527d87e
-- title:
--   Def Fam3: side positive
-- statement:
--   The Def Fam3 construction uses the side positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L404-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L404-L405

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
open Formalism.L2.DIV.DefFam3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 I0 Ty T J : Type} [Fintype J] (F3 : DefFam3 K G Pl0 I0 Ty T J)

theorem Formalism.L2.DIV.DefFam3.side_positive (P : Subgroup G) (ψ : P →* Kˣ) (Zs : DefSub F3.amb3) (hrow : F3.F.RowsExist P ψ (F3.toSub2 Zs)) :
    (F3.side3 P ψ Zs).Pos := by sorry
