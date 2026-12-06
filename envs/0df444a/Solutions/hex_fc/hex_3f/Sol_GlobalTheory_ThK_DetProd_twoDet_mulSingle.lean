-- Prove2me | solution 1 for GlobalTheory.ThK.DetProd.twoDet_mulSingle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:06:12.039843+00:00
-- url     : https://prove2.me/submissions/15024945-e99a-4654-9689-45d5fea60ba9

import Mathlib
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_df.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSubquotientPrincipalSeries
import Definitions.hex_1c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGlLocalComponentExponentLeOne
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cd.hex_bc.Thm_GlobalTheory_SmGL_det_eq_one_of_mem_unipRad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.DetProd
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DetProd
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ThK.DetProd
theorem _root_.solution (x x' : ℕ) (χ₁ χ₂ : kˣ →* ℂˣ) (a : Fin 2) (u : GL (Fin (![x, x'] a)) k)
    (hu : u ∈ unipB k (Fin (![x, x'] a))) : twoDet x x' χ₁ χ₂ (Pi.mulSingle a u) = 1 := by
  have hdet : ∀ b, Matrix.GeneralLinearGroup.det
      ((Pi.mulSingle a u : ∀ b, GL (Fin (![x, x'] b)) k) b) = 1 := fun b => by
    by_cases hb : b = a
    · subst hb
      rw [Pi.mulSingle_eq_same]
      exact det_eq_one_of_mem_unipRad k hu
    · rw [Pi.mulSingle_eq_of_ne hb, map_one]
  change χ₁ (Matrix.GeneralLinearGroup.det ((Pi.mulSingle a u : ∀ b, GL (Fin (![x, x'] b)) k) 0)) *
    χ₂ (Matrix.GeneralLinearGroup.det ((Pi.mulSingle a u : ∀ b, GL (Fin (![x, x'] b)) k) 1)) = 1
  rw [hdet, hdet, map_one, map_one, one_mul]
end GlobalTheory.ThK.DetProd
