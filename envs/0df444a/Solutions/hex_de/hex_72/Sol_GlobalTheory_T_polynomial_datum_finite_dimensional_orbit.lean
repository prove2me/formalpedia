-- Prove2me | solution 1 for GlobalTheory.T.polynomial_datum_finite_dimensional_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:03.58774+00:00
-- url     : https://prove2.me/submissions/31248070-f6c8-4b9e-8200-ed8352151995

import Mathlib
import Definitions.hex_60.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumFiniteDimensionalOrbit
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_75.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumFiniteDimensionalOrbitStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_93.hex_a0.Thm_GlobalTheory_FockKFin_polData_kfin
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W)
    (r s r' s' : ℕ), GlobalTheory.ThK.KP → GlobalTheory.ThK.IsPair B M χX χW om r s r' s' → ∀ Φ ∈ GlobalTheory.ThK.PolData B M,
      ∃ S : Submodule ℂ (GlobalTheory.ThK.Fn F n d), FiniteDimensional ℂ S ∧ S ≤ GlobalTheory.ThK.PolData B M ∧ ∀ k ∈ KInf σ W B.emb, om (1, k) Φ ∈ S := by
  first | exact @GlobalTheory.FockKFin.polData_kfin | exact GlobalTheory.FockKFin.polData_kfin | (intros; apply GlobalTheory.FockKFin.polData_kfin <;> assumption)
end _root_.GlobalTheory.T
