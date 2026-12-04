-- Prove2me | Theorems.hex_2b.hex_fe.Thm_GlobalTheory_DefU_Inert_pInf_conjAd
-- name    : GlobalTheory.DefU.Inert.pInf_conjAd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:37:24.277785+00:00
-- url     : https://prove2.me/theorems/2bfe5a75-33ce-51ca-a4eb-5b6d78f74974
-- title:
--   Inert: p Inf conj Ad
-- statement:
--   The Inert construction uses the p Inf conj Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FixedPlaceUnitaryLocalPointsEquivLocalUnitaryGro.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FixedPlaceUnitaryLocalPointsEquivLocalUnitaryGro.lean#L49-L50

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_c8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedPlaceUnitaryLocalPointsEquivLocalUnitaryGro
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.Inert
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.DefU.Inert.pInf_conjAd (x : Ad E) : pInf E (conjAd E x) = star (pInf E x) := by sorry
