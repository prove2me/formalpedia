-- Prove2me | Theorems.hex_31.hex_b4.Thm_PositivityTheory_ThKCT_Ker_split_triv
-- name    : PositivityTheory.ThKCT.Ker.split_triv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:10:42.261541+00:00
-- url     : https://prove2.me/theorems/31b4438e-e75e-5085-ba4d-5ab26f4f4b42
-- title:
--   Ker: split triv
-- statement:
--   The Ker construction uses the split triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/TwoExp.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/TwoExp.lean#L14-L21

import Definitions.hex_6f.hex_07.Def_Development_WeilBound_ThetaLifts_SmallCones_KerPol
import Definitions.hex_08.hex_de.Def_Development_WeilBound_ThetaLifts_SmallCones_TwoExp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open Matrix (vecMulVec)

theorem PositivityTheory.ThKCT.Ker.split_triv {A I J : Type} {e : I → A → ℂ} {c : I → ℂ} {j : J → I} (hj : Function.Injective j) (h1 : ∀ k a, e (j k) a = 1)
    {a : A} {S : ℂ} (h : HasSum (fun i => c i * e i a) S) :
    HasSum (fun i : ↥(Set.range j)ᶜ => c i * e i a) (S - ∑' k, c (j k)) := by sorry
