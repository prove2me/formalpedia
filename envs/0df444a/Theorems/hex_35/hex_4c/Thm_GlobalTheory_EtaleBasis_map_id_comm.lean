-- Prove2me | Theorems.hex_35.hex_4c.Thm_GlobalTheory_EtaleBasis_map_id_comm
-- name    : GlobalTheory.EtaleBasis.map_id_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:50:53.802906+00:00
-- url     : https://prove2.me/theorems/354c9399-9581-5427-a069-eeda28bf83f9
-- title:
--   Etale Basis: map id comm
-- statement:
--   The Etale Basis construction uses the map id comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanRangeMap.lean#L150-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanRangeMap.lean#L150-L157

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_d3.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLatticStatement
import Definitions.hex_d8.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtalePhiMatrixDecompletionToWachStatement
import Definitions.hex_0b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRangeMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.EtaleBasis

theorem GlobalTheory.EtaleBasis.map_id_comm {Z O W : Type} [CommRing Z] [CommRing O] [CommRing W] [Algebra Z O]
    [Algebra Z W] (f g : W →ₐ[Z] W) (h : ∀ w, f (g w) = g (f w)) (x : O ⊗[Z] W) :
    Algebra.TensorProduct.map (AlgHom.id O O) f (Algebra.TensorProduct.map (AlgHom.id O O) g x) =
    Algebra.TensorProduct.map (AlgHom.id O O) g (Algebra.TensorProduct.map (AlgHom.id O O) f x) := by sorry
