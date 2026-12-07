-- Prove2me | Theorems.hex_37.hex_94.Thm_GlobalTheory_EvZeroStd_stdB_add_insP
-- name    : GlobalTheory.EvZeroStd.stdB_add_insP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:29:55.339881+00:00
-- url     : https://prove2.me/theorems/379437bd-2b4e-58f0-89f9-bb653e1cd5dd
-- title:
--   Ev Zero Std: std B add ins P
-- statement:
--   The Ev Zero Std construction uses the std B add ins P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLocalSchwartzIntertwine.lean#L241-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLocalSchwartzIntertwine.lean#L241-L302

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
import Definitions.hex_fd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantOfClose
import Definitions.hex_f3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocalSchwartzIntertwine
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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.EvZeroStd.stdB_add_insP (ν : kˣ →* ℂˣ) {ϖ : kˣ} (hϖ : GlobalTheory.SplitFlip.IsUnif ϖ) (c b a' : ℕ)
    (Y : Matrix (Fin a') (Fin (b + a')) k) (Z : Matrix (Fin a') (Fin (b + 2 + a')) k)
    (hZ : ∀ i (j : Fin (b + 2 + a')), (j : ℕ) ≠ b + 1 → Z i j = 0) :
    stdB ν ϖ c (b + 2) a' (Z + Y * (insP k b a')ᵀ) =
      stdB ν ϖ c b a' Y * colInd (ϖ ^ c) (⟨b + 1, by omega⟩ : Fin (b + 2 + a')) Z := by sorry
