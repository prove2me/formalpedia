-- Prove2me | solution 1 for GlobalTheory.PlaceComponent.mat_ext_ext_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:22.863545+00:00
-- url     : https://prove2.me/submissions/5db25d0e-adfa-47a2-8924-2c8075aac508

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_29.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryComponentAtPlaceLaws
import Theorems.hex_97.hex_9f.Thm_GlobalTheory_PlaceComponent_tens_comp
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_9e.hex_b5.Thm_GlobalTheory_AutFunCompare_mat_extH
import Theorems.hex_3b.hex_24.Thm_GlobalTheory_AutFunCompare_mat_mapH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceComponent
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
  {R R' R'' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] [CommRing R''] [Algebra F R'']
namespace GlobalTheory.PlaceComponent
theorem _root_.solution (φ : R'' →ₐ[F] R) (j : R →ₗ[F] R') (hj : ∀ a b, j (a * b) = j a * j b) (k : R' →ₗ[F] R'')
    (hk : ∀ a b, k (a * b) = k a * k b) (h : ∀ a, k (j (φ a)) = k (j 1) * a) (g : HA R'' σ J) :
    (HA.mat R'' σ J (extH σ J k hk (extH σ J j hj (mapH σ J φ g)))).1 =
      (k (j 1) ⊗ₜ[F] (1 : E)) • (HA.mat R'' σ J g).1 +
        (1 - k (j 1) ⊗ₜ[F] (1 : E)) • (1 : Matrix (Fin M) (Fin M) (R'' ⊗[F] E)) := by
  refine Matrix.ext fun r s => ?_
  have e1 : tensNU (E := E) k hk (tensNU (E := E) j hj 1) = k (j 1) ⊗ₜ[F] (1 : E) := by
    rw [Algebra.TensorProduct.one_def, tensNU_tmul, tensNU_tmul]
  rw [mat_extH, mat_extH, mat_mapH, map_add, tens_comp φ j hj k hk h, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases e : r = s
  · subst e
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, mul_one, mul_one, map_sub, e1]
    ring
  · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne e, mul_zero, mul_zero, mul_zero, map_zero, zero_add, zero_add,
      add_zero]
end GlobalTheory.PlaceComponent
