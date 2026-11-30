-- Prove2me | Theorems.hex_27.hex_23.Thm_CompanionTheory_RgGu_NR_ConjProd_tmap_tprod
-- name    : CompanionTheory.RgGu.NR.ConjProd.tmap_tprod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:36:50.473986+00:00
-- url     : https://prove2.me/theorems/2723e223-f2de-5c72-844c-a138114ab08f
-- title:
--   Conj Prod: tmap tprod
-- statement:
--   The Conj Prod construction uses the tmap tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ConjProd.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ConjProd.lean#L67-L71

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_2e.hex_1f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ConjProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open scoped TensorProduct
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR CompanionTheory.RgGu.NR.ConjProd
variable {α : Type} [Fintype α] {X Y : α → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
  [∀ a, AddCommGroup (Y a)] [∀ a, Module ℂ (Y a)]

theorem CompanionTheory.RgGu.NR.ConjProd.tmap_tprod (φ : ∀ a, X a →ₛₗ[starRingEnd ℂ] Y a) (x : ∀ a, X a) :
    tmap φ (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ (fun a => φ a (x a)) := by sorry
