-- Prove2me | solution 1 for GlobalTheory.UAut.adjA_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:32.196485+00:00
-- url     : https://prove2.me/submissions/3edbc0aa-1057-4b1c-938f-631ba42da708

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_0f.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactUnipFlag
import Theorems.hex_a7.hex_89.Thm_GlobalTheory_UAut_adjA_apply
import Theorems.hex_72.hex_85.Thm_GlobalTheory_AutFunCounterexample_cT_map_gen
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.Mem.UnipCocompact
open Formalism.UG (cT cT_mul cT_one)
open scoped TensorProduct
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
variable {σ J}
omit [NumberField E]
namespace GlobalTheory.UAut
theorem _root_.solution (X : Matrix (Fin n) (Fin n) E) : adjA σ J (X.map (inclR (F := F) (AF F))) =
    (J⁻¹ * cT (σ : E →+* E) X * J).map (inclR (F := F) (AF F)) := by
  rw [adjA_apply, GlobalTheory.AutFunCounterexample.cT_map_gen, Matrix.map_mul, Matrix.map_mul]
end GlobalTheory.UAut
