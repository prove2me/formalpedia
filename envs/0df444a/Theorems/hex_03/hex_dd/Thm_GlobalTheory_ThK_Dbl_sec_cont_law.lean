-- Prove2me | Theorems.hex_03.hex_dd.Thm_GlobalTheory_ThK_Dbl_sec_cont_law
-- name    : GlobalTheory.ThK.Dbl.sec_cont_law
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:34:53.972956+00:00
-- url     : https://prove2.me/theorems/03dd483b-3a18-59a1-8b39-2986376c099a
-- title:
--   Dbl: sec cont law
-- statement:
--   The Dbl construction uses the sec cont law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SecLaw.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SecLaw.lean#L35-L43

import Definitions.hex_67.hex_cb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_Hypotheses2
import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_c5.hex_57.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SecLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GroundTheory.Global
open GlobalTheory.Doubling (absE)
attribute [local instance 100000] measurableSpace_adeleRing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {m n : ℕ}

theorem GlobalTheory.ThK.Dbl.sec_cont_law {Y : Spc F E n} {A : Spc F E m} {ψ : AddChar (AF F) ℂ} {κ : Type} [Fintype κ] {dd} {χ : Chr F E} {om S l}
    (h : IsDbl (σ := σ) (A := A) (Y := Y) (κ := κ) ψ dd χ om S l) {Φ} (hΦ : Φ ∈ schA F κ) :
    (Continuous fun x => l (om x Φ)) ∧ ∀ p t x, IsPar p t → l (om (p * x) Φ) = (χ (Matrix.GeneralLinearGroup.det t) : ℂ) *
      ((absE F E (Matrix.GeneralLinearGroup.det t) : ℝ) : ℂ) ^ (((m : ℂ) - n) / 2 + n / 2) * l (om x Φ) := by sorry
