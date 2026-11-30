-- Prove2me | Theorems.hex_25.hex_31.Thm_GlobalTheory_UnimodCov_unimod_coords
-- name    : GlobalTheory.UnimodCov.unimod_coords
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:13:31.015664+00:00
-- url     : https://prove2.me/theorems/25316a79-f46f-513b-9674-5153ad0f8799
-- title:
--   Unimod Cov: unimod coords
-- statement:
--   The Unimod Cov construction uses the unimod coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnimodularLatticeFundamentalSetVolume.lean#L120-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnimodularLatticeFundamentalSetVolume.lean#L120-L161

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

theorem GlobalTheory.UnimodCov.unimod_coords {K W : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup W] [Module K W]
    [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] (HW : HermSpace K W) {m : ℕ} (L : Submodule (𝓞 K) W)
    (hU : IsUnimod HW L) (e : Module.Basis (Fin m) K W)
    (c : Fin m → FractionalIdeal (𝓞 K)⁰ K) (hc : ∀ i, c i ≠ 0) (hL : ∀ x, x ∈ L ↔ ∀ i, e.repr x i ∈ c i)
    (y : Fin m → K) :
    (∀ i, y i ∈ c i) ↔ ∀ i, ((Matrix.of fun i j => HW.B (e i) (e j)) *ᵥ fun j => star (y j)) i ∈ (c i)⁻¹ := by sorry
