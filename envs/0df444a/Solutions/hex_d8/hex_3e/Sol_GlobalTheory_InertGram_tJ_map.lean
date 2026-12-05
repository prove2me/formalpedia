-- Prove2me | solution 1 for GlobalTheory.InertGram.tJ_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:58:41.607169+00:00
-- url     : https://prove2.me/submissions/f728b1e7-c0f4-4e6e-9bcb-144af8c476d4

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XmApply
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Definitions.hex_92.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnimodularGramInverseInertPlace
import Theorems.hex_cd.hex_5c.Thm_GlobalTheory_InertGram_tJ_eq
import Theorems.hex_90.hex_db.Thm_GlobalTheory_InertGram_tJ_spec
import Theorems.hex_1b.hex_79.Thm_GlobalTheory_InertSelfDual_cA_inclR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.InertGram
open GlobalTheory.InertLocFrame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {L : Type} [Field L]
variable {v : Pl F} {ι : L →+ AE F E} (himg : ∀ z : AE F E, At (evFin F v) z ↔ ∃ x, ι x = z)
  (hmul : ∀ x y, ι (x * y) = ι x * ι y)
include himg hmul
theorem solution (hinj : Function.Injective ι) (σ : E →ₐ[F] E) (σL : L →+* L) (hσ : ∀ x, ι (σL x) = cA σ (ι x))
    {m p : Type} (M : Matrix m p E) : tJ ι (M.map σ) = (tJ ι M).map σL := by
  symm; apply tJ_eq himg hmul hinj; intro i j
  have h1 : cA σ (ι 1) = ι 1 := by rw [← hσ, map_one]
  simp only [Matrix.map_apply]
  rw [hσ, tJ_spec himg hmul, map_mul, h1, GlobalTheory.InertSelfDual.cA_inclR]
