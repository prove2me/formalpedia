-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.QuotInv.StabCoord.hAd_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:24:37.14681+00:00
-- url     : https://prove2.me/submissions/037f362d-8a70-499b-9081-c29ab170beb4

import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMatPair
import Theorems.hex_fa.hex_6f.Thm_GlobalTheory_ThK_LemF_QuotInv_StabCoord_hAd_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv GlobalTheory.ThK.LemF.QuotInv.StabCoord
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF.QuotInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ThK.LemF.QuotInv.StabCoord
theorem _root_.solution (z : Fin n → AE F E) : hAd σ J z 0 = 0 := by
  have h := hAd_smul_right (σ := σ) (J := J) 0 z 0
  rw [zero_smul, map_zero, zero_mul] at h
  exact h
end GlobalTheory.ThK.LemF.QuotInv.StabCoord
