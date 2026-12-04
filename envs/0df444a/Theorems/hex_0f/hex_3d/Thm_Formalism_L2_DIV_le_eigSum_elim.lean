-- Prove2me | Theorems.hex_0f.hex_3d.Thm_Formalism_L2_DIV_le_eigSum_elim
-- name    : Formalism.L2.DIV.le_eigSum_elim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:19:30.109482+00:00
-- url     : https://prove2.me/theorems/0f3ddb77-efcd-5549-8b69-717a6c796ef4
-- title:
--   DIV: le eig Sum elim
-- statement:
--   The DIV construction uses the le eig Sum elim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L34-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L34-L52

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
open Formalism.L2.Col
variable {K V I I' : Type} [Field K] [AddCommGroup V] [Module K V] (a : I → Module.End K V)
  (b : I' → Module.End K V)

theorem Formalism.L2.DIV.le_eigSum_elim [FiniteDimensional K V] (hc : PairComm (Sum.elim a b)) (hs : SplitOver (Sum.elim a b))
    (C : (I → K) → Prop) :
    eigSum a C ≤ eigSum (Sum.elim a b) (fun x => C (fun i => x (Sum.inl i))) := by sorry
