-- Prove2me | Theorems.hex_0d.hex_a2.Thm_GlobalTheory_EvZeroStd_lin_sum
-- name    : GlobalTheory.EvZeroStd.lin_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:28:17.120235+00:00
-- url     : https://prove2.me/theorems/0da29c59-2e15-5e8a-9911-df4c3df7d01f
-- title:
--   Ev Zero Std: lin sum
-- statement:
--   The Ev Zero Std construction uses the lin sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLocalSchwartzIntertwine.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLocalSchwartzIntertwine.lean#L35-L43

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
import Definitions.hex_fd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantOfClose
import Definitions.hex_f3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocalSchwartzIntertwine
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone GlobalTheory.EvZeroStd
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EvZeroStd
variable {X : Type} [TopologicalSpace X]
variable {L : (X → ℂ) → ℂ}

theorem GlobalTheory.EvZeroStd.lin_sum (hL : ∀ f ∈ SB X, ∀ g ∈ SB X, ∀ z : ℂ, L (z • f + g) = z * L f + L g) {ι : Type} (t : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i, f i ∈ SB X) : L (∑ i ∈ t, f i) = ∑ i ∈ t, L (f i) := by sorry
