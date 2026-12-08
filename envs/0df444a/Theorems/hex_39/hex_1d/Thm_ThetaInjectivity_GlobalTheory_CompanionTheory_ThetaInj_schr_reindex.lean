-- Prove2me | Theorems.hex_39.hex_1d.Thm_ThetaInjectivity_GlobalTheory_CompanionTheory_ThetaInj_schr_reindex
-- name    : ThetaInjectivity.GlobalTheory.CompanionTheory.ThetaInj.schr_reindex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:30:20.762277+00:00
-- url     : https://prove2.me/theorems/391decdf-7e09-5198-99ad-b554b1d1cf49
-- title:
--   Theta Inj: schr reindex
-- statement:
--   The Theta Inj construction uses the schr reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformInjOnAdelicSchwartzSpace.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformInjOnAdelicSchwartzSpace.lean#L18-L25

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_ad.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTransportAdelicSchwartzThetaTrans
import Definitions.hex_14.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformInjOnAdelicSchwartzSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ThetaInjectivity
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ThetaInjectivity.GlobalTheory ThetaInjectivity.GlobalTheory.CompanionTheory ThetaInjectivity.GlobalTheory.CompanionTheory.ThetaInj

theorem ThetaInjectivity.GlobalTheory.CompanionTheory.ThetaInj.schr_reindex {R : Type} [CommRing R] [Invertible (2 : R)] (ψ : AddChar R ℂ) {κ κ' : Type}
    [Fintype κ] [Fintype κ'] (σ : κ ≃ κ') (w : (κ' → R) × (κ' → R)) (φ : (κ → R) → ℂ) (x : κ' → R) :
    GlobalTheory.WeilM.schr ψ w (fun u : κ' → R => φ (u ∘ σ)) x =
      GlobalTheory.WeilM.schr ψ (w.1 ∘ σ, w.2 ∘ σ) φ (x ∘ σ) := by sorry
