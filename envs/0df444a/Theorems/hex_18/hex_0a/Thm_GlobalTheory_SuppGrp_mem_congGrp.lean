-- Prove2me | Theorems.hex_18.hex_0a.Thm_GlobalTheory_SuppGrp_mem_congGrp
-- name    : GlobalTheory.SuppGrp.mem_congGrp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T02:25:52.805247+00:00
-- url     : https://prove2.me/theorems/180aadbd-4aea-5b8c-9cc3-72be07361de2
-- title:
--   Supp Grp: mem cong Grp
-- statement:
--   The Supp Grp construction uses the mem cong Grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSupportedSubgroupOfSuppAtSplitPlaceMem.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSupportedSubgroupOfSuppAtSplitPlaceMem.lean#L20-L30

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSupportedSubgroupOfSuppAtSplitPlaceMem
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SuppGrp
open GlobalTheory.FinPl

theorem GlobalTheory.SuppGrp.mem_congGrp {D : D7} (V : HSp D) (I : Ideal (AE D)) (g : GA D V) (h : ∀ i j, (mt V g - 1) i j ∈ I) :
    g ∈ congGrp V I := by sorry
