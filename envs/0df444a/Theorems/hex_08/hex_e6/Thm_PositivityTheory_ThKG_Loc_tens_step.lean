-- Prove2me | Theorems.hex_08.hex_e6.Thm_PositivityTheory_ThKG_Loc_tens_step
-- name    : PositivityTheory.ThKG.Loc.tens_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:58:28.107693+00:00
-- url     : https://prove2.me/theorems/08e61fa4-f0c0-5a03-933d-17bffb2e09e6
-- title:
--   Loc: tens step
-- statement:
--   The Loc construction uses the tens step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/MemPolData.lean#L189-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/MemPolData.lean#L189-L200

import Definitions.hex_96.hex_0c.Def_Development_WeilBound_ThetaLifts_LocalTheory_AdmissiblePureTensorSchwartz
import Definitions.hex_d2.hex_5c.Def_Development_WeilBound_ThetaLifts_LocalTheory_MemPolData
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d n₁ d₁ : ℕ} {Y : Spc F E n} {W : Spc F E d} {Y₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E}
  {M : Model σ Y W} {om : Rep σ Y W} {M₁ : Model σ Y₁ W₁} {om₁ : Rep σ Y₁ W₁} {H' : Plane E d d₁} {χ : Chr F E} {r : ℝ}
  {S : ∀ v : Pl F, Submodule ℂ (Fl F v n d)} {S₁ : ∀ v : Pl F, Submodule ℂ (Fl F v n₁ d₁)} {Ev : Fn F n d → Fn F n₁ d₁}
  {L : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁)} {Λ : ∀ v : Pl F, Fl F v n d →ₗ[ℂ] Fl F v n₁ d₁}

theorem PositivityTheory.ThKG.Loc.tens_step {T : Finset (Pl F)} {P P₁ : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup P₁] [Module ℂ P₁] {Q Q₁ : Pl F → Type}
    [∀ v, AddCommGroup (Q v)] [∀ v, Module ℂ (Q v)] [∀ v, AddCommGroup (Q₁ v)] [∀ v, Module ℂ (Q₁ v)] (li : P →ₗ[ℂ] P₁)
    (lf : ∀ v, Q v →ₗ[ℂ] Q₁ v) (c : ℂ) (w : Pl F → ℂ) {ι ι' : Type} [Fintype ι] [Fintype ι'] (x : ι → P) (y : ι → ∀ v, Q v)
    (x' : ι' → P) (y' : ι' → ∀ v, Q v)
    (h : ∑ i, x i ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ fun v : T => y i v) = ∑ j, x' j ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ fun v : T => y' j v))
    (k : ℂ) : ∑ i, ((k * c * ∏ v ∈ T, w v) • li (x i)) ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ fun v : T => lf v (y i v)) =
      ∑ j, (k • c • li (x' j)) ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ fun v : T => w v • lf v (y' j v)) := by sorry
