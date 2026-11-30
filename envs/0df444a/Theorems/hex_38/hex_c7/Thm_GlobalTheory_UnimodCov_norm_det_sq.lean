-- Prove2me | Theorems.hex_38.hex_c7.Thm_GlobalTheory_UnimodCov_norm_det_sq
-- name    : GlobalTheory.UnimodCov.norm_det_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:12:12.883337+00:00
-- url     : https://prove2.me/theorems/38c7c01b-2751-504a-afe8-38fd74611777
-- title:
--   Unimod Cov: norm det sq
-- statement:
--   The Unimod Cov construction uses the norm det sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnimodularLatticeFundamentalSetVolume.lean#L180-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnimodularLatticeFundamentalSetVolume.lean#L180-L193

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_72.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundIpow
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_2e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularLatticeFundamentalSetVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UnimodCov
open GlobalTheory.HomCovolume
attribute [local instance] GlobalTheory.HomCovolume.haar_two

theorem GlobalTheory.UnimodCov.norm_det_sq {K W : Type} [Field K] [StarRing K] [AddCommGroup W] [Module K W]
    (HW : HermSpace K W) {k : ℕ} (e : Module.Basis (Fin (k + 1)) K W) (σ : K →+* ℂ) (Ψ : W → Fin (k + 1) → ℂ)
    (hherm : ∀ x y, herm (Hb k) (Ψ x) (Ψ y) = σ (HW.B x y)) :
    ‖(Matrix.of fun j i => Ψ (e i) j).det‖ ^ 2 = ‖σ (Matrix.of fun i j => HW.B (e i) (e j)).det‖ := by sorry
