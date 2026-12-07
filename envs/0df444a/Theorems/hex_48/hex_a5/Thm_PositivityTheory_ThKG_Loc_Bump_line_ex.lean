-- Prove2me | Theorems.hex_48.hex_a5.Thm_PositivityTheory_ThKG_Loc_Bump_line_ex
-- name    : PositivityTheory.ThKG.Loc.Bump.line_ex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:12:54.206481+00:00
-- url     : https://prove2.me/theorems/48a54698-884a-5dd9-a2fb-436deddf167f
-- title:
--   Bump: line ex
-- statement:
--   The Bump construction uses the line ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SliceLine.lean#L181-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SliceLine.lean#L181-L259

import Definitions.hex_29.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_TracePiReal
import Definitions.hex_43.hex_a1.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceAn
import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Definitions.hex_bc.hex_5d.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneAd
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_d9.hex_50.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceLine
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKCT PositivityTheory.ThKF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E}
variable {M : Model σ X W} {M₁ : Model σ X₁ W₁} {H : Plane E n n₁} {H' : Plane E d d₁} {e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁}
  {u : (AE F E)ˣ → Matrix (Fin n) (Fin d) (AE F E)} {ei ev}

theorem PositivityTheory.ThKG.Loc.Bump.line_ex (hS : Slice) (hH : ArchHeis) (hU : ArchUniq) (hc : Cfg B M M₁ H H' e u) (hl : IsEvLoc M M₁ e ei ev) {lift}
    (hL : IsLift σ B lift) : ∃ A : (InfinitePlace F → ℂ) → SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁),
      (∀ f, Continuous fun c => A c f) ∧ (∀ c f, A c f = ei (opI (M.co.rho B.ψ (lift c • u 1)) f)) ∧
      ∀ (q : Seminorm ℂ (SInf F (Fin n₁ × Fin d₁))) (N : ℕ), Continuous q → ∃ p : Seminorm ℂ (SInf F (Fin n × Fin d)),
        Continuous p ∧ ∀ c f, q (A c f) * (1 + ‖c‖) ^ N ≤ p f := by sorry
