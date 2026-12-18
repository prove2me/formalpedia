-- Prove2me | Theorems.hex_15.hex_7c.Thm_GlobalTheory_LineCuspAll_exists_isom
-- name    : GlobalTheory.LineCuspAll.exists_isom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T04:59:08.999486+00:00
-- url     : https://prove2.me/theorems/157caf9a-9315-588e-9eda-2c434e3800a3
-- title:
--   Line Cusp All: exists isom
-- statement:
--   The Line Cusp All construction uses the exists isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstTermZeroAllLines.lean#L107-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstTermZeroAllLines.lean#L107-L146

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTen
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_76.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormYXNeZero
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_d6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstTermZeroAllLines
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.ThKLiftCusp GlobalTheory.ThKOrthVInt
noncomputable section
open GlobalTheory GlobalTheory.LineCuspAll
open GlobalTheory.ThKLineCusp
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.LineCuspAll.exists_isom [CharZero E] (hσ : ∀ x, σ (σ x) = x) (hsk : ∀ i j, σ (J j i) = -J i j) (hd : J.det ≠ 0)
    {x y : Fin n → E} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : form σ J x x = 0) (hy : form σ J y y = 0) :
    ∃ T : Matrix (Fin n) (Fin n) E, (∀ z w, form σ J (T *ᵥ z) (T *ᵥ w) = form σ J z w) ∧ T *ᵥ x = y := by sorry
