-- Prove2me | Theorems.hex_1a.hex_c6.Thm_GlobalTheory_GenericUnitary_IsComplementaryProduct_isUnitarisable_one
-- name    : GlobalTheory.GenericUnitary.IsComplementaryProduct.isUnitarisable_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:46:17.704223+00:00
-- url     : https://prove2.me/theorems/1ac6a6ea-ec44-5fb3-a1e0-f3181e18f8b7
-- title:
--   Is Complementary Product: is Unitarisable one
-- statement:
--   The Is Complementary Product construction uses the is Unitarisable one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsComplementaryProductAbsPow.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsComplementaryProductAbsPow.lean#L18-L40

import Mathlib
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_cd.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsComplementaryProductAbsPow_fc185338c5a132da
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open GlobalTheory GlobalTheory.GenericUnitary
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.GenericUnitary.IsComplementaryProduct.isUnitarisable_one {π : Representation ℂ (GL (Fin 1) k) V}
    (H : IsComplementaryProduct π) : IsUnitarisable π := by sorry
