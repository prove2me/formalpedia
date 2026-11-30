-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.fn_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:31:49.056661+00:00
-- url     : https://prove2.me/submissions/54111d73-473b-43d1-bad0-d659fe61892b

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_db.hex_25.Thm_GlobalTheory_HatNF_Den_of_fns
import Theorems.hex_7d.hex_b8.Thm_GlobalTheory_HatNF_Den_fm_comm
import Theorems.hex_a7.hex_12.Thm_GlobalTheory_HatNF_Den_mDr
import Theorems.hex_ab.hex_03.Thm_GlobalTheory_HatNF_Den_mDrb
import Theorems.hex_6f.hex_88.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GGi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.Den
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
omit [StarRing A]
namespace GlobalTheory.HatNF.Den
theorem _root_.solution {z : A} (hz : z ∈ L.fns) : z * L.GGi * L.G = L.Dr * L.Drb * z := by
  show z * L.GGi * (L.Dr * L.Drb * L.GG) = L.Dr * L.Drb * z
  have c1 : Commute L.GGi L.Dr := fm_comm L (of_fns L (m_GGi L)) (mDr L)
  have c2 : Commute L.GGi L.Drb := fm_comm L (of_fns L (m_GGi L)) (mDrb L)
  have c3 : Commute z (L.Dr * L.Drb) := fm_comm L (of_fns L hz) (mul_mem (mDr L) (mDrb L))
  simp only [mul_assoc]
  rw [c1.left_comm, c2.left_comm, L.GGi_GG, mul_one, ← mul_assoc L.Dr L.Drb z, ← c3.eq]
end GlobalTheory.HatNF.Den
