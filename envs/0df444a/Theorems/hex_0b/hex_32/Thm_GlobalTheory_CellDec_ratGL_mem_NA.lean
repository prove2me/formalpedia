-- Prove2me | Theorems.hex_0b.hex_32.Thm_GlobalTheory_CellDec_ratGL_mem_NA
-- name    : GlobalTheory.CellDec.ratGL_mem_NA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:41:20.034142+00:00
-- url     : https://prove2.me/theorems/0b3237ae-ac85-55fa-bc7b-28e689bffb66
-- title:
--   Cell Dec: rat GL mem NA
-- statement:
--   The Cell Dec construction uses the rat GL mem NA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFundamentalDomainRationalUpperUnitriangula.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFundamentalDomainRationalUpperUnitriangula.lean#L21-L25

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_f6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueRatUnitriangularMulEntriesMemFundameStatement
import Definitions.hex_f6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactAdelicUnitriangularEntriesMemCompactStatement
import Definitions.hex_5b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalDomainRationalUpperUnitriangula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellDec
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.CellDec.ratGL_mem_NA {γ : GL (Fin n) E} (hγ : γ ∈ GlobalTheory.SmGL.unipB E (Fin n)) : ratGL E n γ ∈ NA E n := by sorry
