-- Prove2me | Theorems.hex_22.hex_3d.Thm_GlobalTheory_PlaceRead_TupAt_splitK_of_prime
-- name    : GlobalTheory.PlaceRead.TupAt.splitK_of_prime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T09:24:09.017742+00:00
-- url     : https://prove2.me/theorems/223df284-4af8-577b-8b96-11652d6fe7e2
-- title:
--   Tup At: split K of prime
-- statement:
--   The Tup At construction uses the split K of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistingOkClassAtPlace.lean#L24-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistingOkClassAtPlace.lean#L24-L52

import Mathlib
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockOfApply
import Definitions.hex_a2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistCharacterOfArtin
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Definitions.hex_8e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LargeCoefficientFieldContainsTwistValues
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_1f.hex_64.Def_Formalism_LocalToGlobal_UnitaryNorms_RamificationIdxEqOneOfNotDvd
import Definitions.hex_ce.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistingOkClassAtPlace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK
import Theorems.hex_07.hex_9c.Thm_Formalism_HC_Der_splitK
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.PlaceRead GlobalTheory.PlaceRead.TupAt
open Formalism.IndefR Formalism.IndefR.Links Formalism.L2.DIV GlobalTheory.SeriesTie Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {D : D7}

theorem GlobalTheory.PlaceRead.TupAt.splitK_of_prime (P : PlE D.host) (hp : (Ideal.absNorm P.asIdeal).Prime)
    (hn : ¬ Ideal.absNorm P.asIdeal ∣ 30 * D.host.condN) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ D.host.cls p = .splitK ∧ ((p : 𝓞 D.host.E) ∈ P.asIdeal) := by sorry
