-- Prove2me | Theorems.hex_3e.hex_76.Thm_GlobalTheory_CompanionTheory_PlaneSA_Box_adele_box
-- name    : GlobalTheory.CompanionTheory.PlaneSA.Box.adele_box
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:21:45.592675+00:00
-- url     : https://prove2.me/theorems/3e7636a4-edf6-5887-9930-3cc4894c8a8c
-- title:
--   Box: adele box
-- statement:
--   The Box construction uses the adele box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicQuaternionNeighbourhood.lean#L82-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicQuaternionNeighbourhood.lean#L82-L119

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Box
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.PlaneSA.Box.adele_box (x : AF F) (W : Set (AF F)) (hW : W ∈ 𝓝 x) :
    ∃ T : Finset (Pl F), ∃ U : (u : Pl F) → Set (Kp u),
      (∀ u, U u ∈ 𝓝 (proj u x)) ∧ (∀ w : InfinitePlace F, (Sum.inl w : Pl F) ∈ T) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), (Sum.inr v : Pl F) ∉ T → U (Sum.inr v) ⊆ Ov v) ∧
      ∀ y : AF F, (∀ u ∈ T, proj u y ∈ U u) →
        (∀ v : HeightOneSpectrum (𝓞 F), (Sum.inr v : Pl F) ∉ T → proj (Sum.inr v) y ∈ Ov v) → y ∈ W := by sorry
