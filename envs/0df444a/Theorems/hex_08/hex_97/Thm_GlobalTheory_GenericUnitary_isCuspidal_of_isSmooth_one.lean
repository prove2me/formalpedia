-- Prove2me | Theorems.hex_08.hex_97.Thm_GlobalTheory_GenericUnitary_isCuspidal_of_isSmooth_one
-- name    : GlobalTheory.GenericUnitary.isCuspidal_of_isSmooth_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:48:25.577642+00:00
-- url     : https://prove2.me/theorems/0897a540-9a0d-5450-9919-7c00866e3f35
-- title:
--   Generic Unitary: is Cuspidal of is Smooth one
-- statement:
--   The Generic Unitary construction uses the is Cuspidal of is Smooth one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsComplementaryProductAbsPow.lean#L55-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsComplementaryProductAbsPow.lean#L55-L64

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
omit [ValuativeRel k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.GenericUnitary.isCuspidal_of_isSmooth_one {π : Representation ℂ (GL (Fin 1) k) V} (hs : IsSmooth π) : IsCuspidal π := by sorry
