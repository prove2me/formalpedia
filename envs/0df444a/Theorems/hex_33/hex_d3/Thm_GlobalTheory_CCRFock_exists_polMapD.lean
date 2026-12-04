-- Prove2me | Theorems.hex_33.hex_d3.Thm_GlobalTheory_CCRFock_exists_polMapD
-- name    : GlobalTheory.CCRFock.exists_polMapD
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:03:46.209189+00:00
-- url     : https://prove2.me/theorems/33d35416-3f98-5cdf-ad19-f2595c8ba350
-- title:
--   CCRFock: exists pol Map D
-- statement:
--   The CCRFock construction uses the exists pol Map D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PderivProdRenameSigmaOfNotMem.lean#L142-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PderivProdRenameSigmaOfNotMem.lean#L142-L152

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_e2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEval
import Definitions.hex_11.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PderivProdRenameSigmaOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.HoweD
noncomputable section
open GlobalTheory GlobalTheory.CCRFock
open MvPolynomial

theorem GlobalTheory.CCRFock.exists_polMapD : ∀ (W : Type) [Fintype W] [DecidableEq W] (Λ : W → Type),
    ∃ θ : (⨂[ℂ] w : W, MvPolynomial (Λ w) ℂ) →ₗ[ℂ] MvPolynomial (Σ w, Λ w) ℂ, Function.Injective θ ∧
      ∀ (w : W) (l : Λ w) (T : ⨂[ℂ] w : W, MvPolynomial (Λ w) ℂ),
        θ (atPl (V := fun w => MvPolynomial (Λ w) ℂ) w (LinearMap.mulLeft ℂ (MvPolynomial.X l)) T) =
            MvPolynomial.X ⟨w, l⟩ * θ T ∧
          θ (atPl (V := fun w => MvPolynomial (Λ w) ℂ) w (MvPolynomial.pderiv l).toLinearMap T) =
            MvPolynomial.pderiv ⟨w, l⟩ (θ T) := by sorry
