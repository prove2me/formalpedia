-- Prove2me | solution 1 for GlobalTheory.ThKUTrCont.exists_nat_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:17:38.098985+00:00
-- url     : https://prove2.me/submissions/689b9d72-46a6-4178-8cc4-ca9cd7d96f6c

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_11.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitaryNormalForm
import Theorems.hex_c8.hex_e6.Thm_Formalism_UG_P_levelafC_mem
import Theorems.hex_a5.hex_a4.Thm_Formalism_UG_P_levelafC_mul
import Theorems.hex_d7.hex_7e.Thm_Formalism_UG_P_levelaf_denom
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKUTrCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Formalism.MainNotions.S
namespace GlobalTheory.ThKUTrCont
theorem _root_.solution (x : E ⊗[F] Formalism.MainNotions.S.Af F) : ∃ N : ℕ, 1 ≤ N ∧ (N : E ⊗[F] Formalism.MainNotions.S.Af F) * x ∈ IntAf F E := by
  obtain ⟨d, hd0, hd⟩ := Formalism.UG.P.levelaf_denom (F := F) (E := E) x
  obtain ⟨N, hN, d', e⟩ := GlobalTheory.AutInhab.exists_nat_multiple d hd0
  refine ⟨N, hN, ?_⟩
  rw [← GlobalTheory.AutInhab.levelafC_natCast, ← e, Formalism.UG.P.levelafC_mul, mul_assoc]
  exact mul_mem (Formalism.UG.P.levelafC_mem _) hd
end GlobalTheory.ThKUTrCont
