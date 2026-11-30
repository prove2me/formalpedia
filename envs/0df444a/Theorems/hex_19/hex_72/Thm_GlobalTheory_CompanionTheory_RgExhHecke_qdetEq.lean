-- Prove2me | Theorems.hex_19.hex_72.Thm_GlobalTheory_CompanionTheory_RgExhHecke_qdetEq
-- name    : GlobalTheory.CompanionTheory.RgExhHecke.qdetEq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T06:43:15.673536+00:00
-- url     : https://prove2.me/theorems/19729b98-5005-4b7d-ac12-1f1f6db0de2b
-- title:
--   Rg Exh Hecke: qdet Eq
-- statement:
--   The Rg Exh Hecke construction uses the qdet Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/QuantumDeterminantEquality.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/QuantumDeterminantEquality.lean#L20-L22

import Mathlib
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_f7.hex_a9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_CapelliCentralStatement
import Definitions.hex_cc.hex_d6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantEquality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhHecke

theorem GlobalTheory.CompanionTheory.RgExhHecke.qdetEq : ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M]
    (E : Fin n → Fin n → Module.End ℂ M) (x : ℂ), qdet E x = capelliC E x := by sorry
