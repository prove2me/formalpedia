-- Prove2me | Theorems.hex_0f.hex_07.Thm_GlobalTheory_WeilTieCompare_isWeil_of_tied
-- name    : GlobalTheory.WeilTieCompare.isWeil_of_tied
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T17:08:11.353129+00:00
-- url     : https://prove2.me/theorems/0f079fbc-c895-571f-8ac6-6eb978beb6ea
-- title:
--   Weil Tie Compare: is Weil of tied
-- statement:
--   The Weil Tie Compare construction uses the is Weil of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OffCharsSeparates.lean#L329-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OffCharsSeparates.lean#L329-L349

import Mathlib
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaContinuous
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}

theorem GlobalTheory.WeilTieCompare.isWeil_of_tied (Wl : WeilTied D X T) (hm : ExactModulus Wl) {A B : HSp D} (hr : A.rank < B.rank) {χA χB}
    (hs : SplittingKernelQuotients.IsSplitting A B (T.eChr χA) (T.eChr χB)) {E : X.Sch A B ≃ₗ[ℂ] HeisenbergWeilMatrices.Theta Wl.ψ A B}
    (hE : ∀ Φ, Wl.evS A B Φ ∘ kap A B = E Φ) {N : SplittingKernelQuotients.Rep Wl.ψ A B}
    (hN : ∀ p Φ, E (Wl.om A B χA χB p Φ) = N p (E Φ)) : HeisenbergWeilMatrices.IsWeil Wl.ψ (T.eChr χA) (T.eChr χB) N := by sorry
