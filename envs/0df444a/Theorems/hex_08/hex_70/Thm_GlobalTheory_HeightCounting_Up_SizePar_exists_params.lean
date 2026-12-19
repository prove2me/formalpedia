-- Prove2me | Theorems.hex_08.hex_70.Thm_GlobalTheory_HeightCounting_Up_SizePar_exists_params
-- name    : GlobalTheory.HeightCounting.Up.SizePar.exists_params
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T07:32:45.083904+00:00
-- url     : https://prove2.me/theorems/08709402-66e8-582c-89af-f5a44e13e845
-- title:
--   Size Par: exists params
-- statement:
--   The Size Par construction uses the exists params property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SizeParametersNonempty.lean#L135-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SizeParametersNonempty.lean#L135-L139

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_37.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiesBOfExplicit
import Definitions.hex_7d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsExplicitParameters
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNumAt
import Definitions.hex_80.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ForcedContentEqOverSameChoices
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_d0.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndicesPairingLengthsVanishOffTwistedPlacesStatement
import Definitions.hex_2e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SizeParametersNonempty
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Col2
open Formalism.MainNotions.Inhab Formalism.BasicNotions.TH Formalism.L2.GlobalTheoryTheory IsDedekindDomain NumberField GlobalTheory.EX GlobalTheory.EX.OB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.SizePar

theorem GlobalTheory.HeightCounting.Up.SizePar.exists_params :
    (∀ hL : GlobalTheory.Published.LocalLanglandsGL, AtMem hL fun _ _ _ _ w Z _ _ _ _ _ _ => ∃ L : SizeData₂ (w.D Z), Nonempty (ParameterChoice' (w.D Z) L)) ∧
      AllSt fun _ _ _ _ _ _ x => (∃ L : SizeData₂ (Dof x), Nonempty (ParameterChoice' (Dof x) L)) ∧
        ∀ Lc : LocAll (lay0 (Dof x)), ∃ L : SizeData₂ (withLoc Lc), Nonempty (ParameterChoice' (withLoc Lc) L) := by sorry
