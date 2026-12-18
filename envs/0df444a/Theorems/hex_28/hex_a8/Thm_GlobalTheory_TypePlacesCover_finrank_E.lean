-- Prove2me | Theorems.hex_28.hex_a8.Thm_GlobalTheory_TypePlacesCover_finrank_E
-- name    : GlobalTheory.TypePlacesCover.finrank_E
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:13:34.567603+00:00
-- url     : https://prove2.me/theorems/28a81d14-ca33-5e0f-9aed-066219c3370f
-- title:
--   Type Places Cover: finrank E
-- statement:
--   The Type Places Cover construction uses the finrank E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodPlacesAllStates.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodPlacesAllStates.lean#L44-L47

import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_50.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSplitPlaceEqFixedTypePrimePlace
import Definitions.hex_ae.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodPlacesAllStates
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_f7.hex_20.Thm_Formalism_HC_Der_finrank_E
import Theorems.hex_4e.hex_62.Thm_Formalism_L2_Col_ChainCounts_finrank_E
import Theorems.hex_6b.hex_91.Thm_Formalism_L2_Col_Fields_Ok_finrank_E
import Theorems.hex_ef.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_finrank_E
import Theorems.hex_51.hex_c6.Thm_GlobalTheory_BasePrimes_finrank_E
import Theorems.hex_7b.hex_44.Thm_GlobalTheory_CharVal_finrank_E
import Theorems.hex_3d.hex_b8.Thm_GlobalTheory_EX_WinLow_finrank_E
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.AUTREP (GAf)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory.LevCmp
open GlobalTheory.TwistChoice (Reading ReadsAt)
noncomputable section
open GlobalTheory GlobalTheory.TypePlacesCover
variable {D : D7}
local notation "cO" => IsCMField.ringOfIntegersComplexConj D.host.E

theorem GlobalTheory.TypePlacesCover.finrank_E (D : D7) : Module.finrank ℚ D.host.E = 2 * D.R.f := by sorry
