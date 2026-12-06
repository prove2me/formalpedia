-- Prove2me | Theorems.hex_05.hex_78.Thm_GlobalTheory_Ggeo_AdmEntInt_kernelDatum_entries_integral_away_from_d
-- name    : GlobalTheory.Ggeo.AdmEntInt.kernelDatum_entries_integral_away_from_d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:45:48.396942+00:00
-- url     : https://prove2.me/theorems/05782ced-8a45-5401-94ce-222cbd1195e7
-- title:
--   Adm Ent Int: kernel Datum entries integral away from d
-- statement:
--   The Adm Ent Int construction uses the kernel Datum entries integral away from d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelDatumEntriesIntegralAwayFromD.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelDatumEntriesIntegralAwayFromD.lean#L25-L41

import Mathlib
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CombOfTied
import Definitions.hex_7d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralJetsRealPlaceLocalBasesStatement
import Definitions.hex_63.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralJetsNormalisedThetaCombinationsAwayDStatement
import Definitions.hex_d7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KvalGeZeroOfIntegralJetsStatement
import Definitions.hex_7a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumEntriesIntegralAwayFromD
import Theorems.hex_c7.hex_6c.Thm_Formalism_BasicNotions_nuRowOK
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Classical

theorem GlobalTheory.Ggeo.AdmEntInt.kernelDatum_entries_integral_away_from_d : GlobalTheory.ThLoc.Inputs → ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), t.Hyp → 3 ≤ D.host.splitBound → ∀ ep be sg, OrbitPlaces.JetIntegralityBis (OrbitPlaces.ofKer (nuRowOK D) t.ent ep be sg) Y := by sorry
