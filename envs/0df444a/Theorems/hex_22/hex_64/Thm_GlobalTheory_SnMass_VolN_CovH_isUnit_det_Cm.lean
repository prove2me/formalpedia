-- Prove2me | Theorems.hex_22.hex_64.Thm_GlobalTheory_SnMass_VolN_CovH_isUnit_det_Cm
-- name    : GlobalTheory.SnMass.VolN.CovH.isUnit_det_Cm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:01:39.214057+00:00
-- url     : https://prove2.me/theorems/22645b36-fdaa-57e1-ac51-43a442625d07
-- title:
--   Cov H: is Unit det Cm
-- statement:
--   The Cov H construction uses the is Unit det Cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L364-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L364-L392

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLattice
import Definitions.hex_4c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeMiddleLatticeHomLatticeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.CovH
open GlobalTheory.HomCovolume GlobalTheory.SnMass.FrameDual GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
variable {E : Type} [Field E] {n : ℕ}
variable {k r : ℕ} (σ : E →+* E) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E) (φ : E →+* ℂ)
  (B : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)

theorem GlobalTheory.SnMass.VolN.CovH.isUnit_det_Cm (hφ : ∀ x, φ (σ x) = star (φ x)) (hB : Bᴴ * Hpk k r * B = J.map φ) (hBu : IsUnit B.det)
    {e g : Fin r → Fin (2 * r + k + 1) → E} {s : Fin r → ℝ} (hs : ∀ a, 0 < s a)
    (he : ∀ a, B *ᵥ mv φ (e a) = (s a : ℂ) • bvec (eI k r a))
    (hg : ∀ a, B *ᵥ mv φ (g a) = ((s a)⁻¹ : ℂ) • bvec (esI k r a))
    {Y : Matrix (Fin (2 * r + k + 1)) (Fin (k + 1)) E} {Ly : Matrix (Fin (k + 1)) (Fin (2 * r + k + 1)) E}
    (hY : Ly * Y = 1)
    (hW : ∀ j b, form σ J (fun i => Y i j) (e b) = 0 ∧ form σ J (fun i => Y i j) (g b) = 0) :
    IsUnit (Cm φ B Y).det := by sorry
