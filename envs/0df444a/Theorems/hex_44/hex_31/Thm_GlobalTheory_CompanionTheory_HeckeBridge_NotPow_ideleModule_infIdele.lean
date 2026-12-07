-- Prove2me | Theorems.hex_44.hex_31.Thm_GlobalTheory_CompanionTheory_HeckeBridge_NotPow_ideleModule_infIdele
-- name    : GlobalTheory.CompanionTheory.HeckeBridge.NotPow.ideleModule_infIdele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:54.052555+00:00
-- url     : https://prove2.me/theorems/4431bcff-5f82-5ab4-9a33-44e317e4314a
-- title:
--   Not Pow: idele Module inf Idele
-- statement:
--   The Not Pow construction uses the idele Module inf Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CmHeckeCharacterNotNormPower.lean#L171-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CmHeckeCharacterNotNormPower.lean#L171-L189

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_32.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousIdeleCircle
import Definitions.hex_6d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaTildeIsUnitArgAtCmTypePlaces
import Definitions.hex_01.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCMTypeOfEmbeddingsCardEqFinrank
import Definitions.hex_51.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CmHeckeCharacterNotNormPower
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_Mem_Chr_unif_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps GlobalTheory.CompanionTheory.HeckeBridge GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar)
open Formalism.L2.Host (unif atFin unif_spec)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeBridge GlobalTheory.CompanionTheory.HeckeBridge.NotPow
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (atInf)

theorem GlobalTheory.CompanionTheory.HeckeBridge.NotPow.ideleModule_infIdele {E : Type} [Field E] [NumberField E] (w : InfinitePlace E)
    (z : (w.Completion)ˣ) :
    (ideleModule E (infIdele E w z) : ℝ) = ‖(z : w.Completion)‖ ^ w.mult := by sorry
