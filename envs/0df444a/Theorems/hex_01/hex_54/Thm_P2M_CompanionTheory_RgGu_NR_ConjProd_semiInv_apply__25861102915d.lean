-- Prove2me | Theorems.hex_01.hex_54.Thm_P2M_CompanionTheory_RgGu_NR_ConjProd_semiInv_apply__25861102915d
-- name    : P2M_CompanionTheory_RgGu_NR_ConjProd_semiInv_apply__25861102915d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:36:49.300929+00:00
-- url     : https://prove2.me/theorems/015499f6-bc16-51d5-9a82-4ec9d984603a
-- title:
--   P2 M Companion Theory Rg Gu NR Conj Prod semi Inv apply  25861102915d: P2 M Companion Theory Rg Gu NR Conj Prod semi Inv apply  25861102915d
-- statement:
--   The P2 M Companion Theory Rg Gu NR Conj Prod semi Inv apply  25861102915d construction uses the P2 M Companion Theory Rg Gu NR Conj Prod semi Inv apply  25861102915d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ConjProd.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ConjProd.lean#L29-L31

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

theorem P2M_CompanionTheory_RgGu_NR_ConjProd_semiInv_apply__25861102915d {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (φ : X →ₛₗ[starRingEnd ℂ] Y) (hφ : Function.Bijective φ) (x : X) : semiInv φ hφ (φ x) = x := by sorry

alias «CompanionTheory».«RgGu».«NR».«ConjProd».«semiInv_apply'» := P2M_CompanionTheory_RgGu_NR_ConjProd_semiInv_apply__25861102915d
