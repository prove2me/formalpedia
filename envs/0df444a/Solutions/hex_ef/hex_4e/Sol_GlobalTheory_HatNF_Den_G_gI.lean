-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.G_gI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:31:43.579458+00:00
-- url     : https://prove2.me/submissions/1820402b-781d-4a78-8d67-dfbc52df5aba

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_db.hex_25.Thm_GlobalTheory_HatNF_Den_of_fns
import Theorems.hex_7d.hex_b8.Thm_GlobalTheory_HatNF_Den_fm_comm
import Theorems.hex_ab.hex_03.Thm_GlobalTheory_HatNF_Den_mDrb
import Theorems.hex_13.hex_22.Thm_GlobalTheory_HatNF_Den_mDri
import Theorems.hex_dd.hex_0b.Thm_GlobalTheory_HatNF_Den_mDrbi
import Theorems.hex_7e.hex_c6.Thm_Formalism_FourierDecayAlt_P_RuleGD_Dr_Dri
import Theorems.hex_27.hex_c6.Thm_Formalism_FourierDecayAlt_P_RuleGD_Drb_Drbi
import Theorems.hex_26.hex_1c.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GG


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
namespace GlobalTheory.HatNF.Den
theorem _root_.solution : L.G * TL.gI L = 1 := by
  show L.Dr * L.Drb * L.GG * (L.Dri * L.Drbi * L.GGi) = 1
  have c1 : Commute L.GG L.Dri := fm_comm L (of_fns L (m_GG L)) (mDri L)
  have c2 : Commute L.Drb L.Dri := fm_comm L (mDrb L) (mDri L)
  have c3 : Commute L.GG L.Drbi := fm_comm L (of_fns L (m_GG L)) (mDrbi L)
  simp only [mul_assoc]
  rw [c1.left_comm, c2.left_comm, c3.left_comm, L.GG_GGi, mul_one, Formalism.FourierDecayAlt.P.RuleGD.Drb_Drbi, mul_one, Formalism.FourierDecayAlt.P.RuleGD.Dr_Dri]
end GlobalTheory.HatNF.Den
