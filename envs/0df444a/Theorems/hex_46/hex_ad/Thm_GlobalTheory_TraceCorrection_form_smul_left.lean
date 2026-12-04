-- Prove2me | Theorems.hex_46.hex_ad.Thm_GlobalTheory_TraceCorrection_form_smul_left
-- name    : GlobalTheory.TraceCorrection.form_smul_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:13:10.971782+00:00
-- url     : https://prove2.me/theorems/46ad3dae-640c-5e65-9cb4-02700e47693d
-- title:
--   Trace Correction: form smul left
-- statement:
--   The Trace Correction construction uses the form smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicDualPartnerSelfDualHermitianLatti.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicDualPartnerSelfDualHermitianLatti.lean#L20-L21

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicDualPartnerSelfDualHermitianLatti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
open GlobalTheory GlobalTheory.TraceCorrection
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.TraceCorrection.form_smul_left (c : E) (x y : Fin n → E) : form σ J (c • x) y = c * form σ J x y := by sorry
