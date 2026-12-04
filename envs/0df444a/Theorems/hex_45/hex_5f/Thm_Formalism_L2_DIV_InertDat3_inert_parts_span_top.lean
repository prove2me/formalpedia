-- Prove2me | Theorems.hex_45.hex_5f.Thm_Formalism_L2_DIV_InertDat3_inert_parts_span_top
-- name    : Formalism.L2.DIV.InertDat3.inert_parts_span_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:17:48.492978+00:00
-- url     : https://prove2.me/theorems/455fe747-8742-5d21-afd6-7a6807577859
-- title:
--   Inert Dat3: inert parts span top
-- statement:
--   The Inert Dat3 construction uses the inert parts span top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L208-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L208-L260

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

theorem Formalism.L2.DIV.InertDat3.inert_parts_span_top {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s) (hD : D.Ok3)
    (hX : ∀ χ ∈ ℓ.X, IsAbsIrrChar χ) (hZ : D.Stable3 Z) {ι : Type} [Fintype ι]
    (ps : ι → Typ3 K Pl0 I0 Ty) (hsep : ∀ i j, i ≠ j → D.DiffAt (ps i) (ps j))
    (hsame : B.Z0 ℓ Z ≤ B.inV0 ℓ (Col.eigSum D.opAll fun x => ∃ i, D.HasRes3 (ps i) x)) :
    (⨆ i, D.part3 ℓ Z (ps i)) = ⊤ := by sorry
