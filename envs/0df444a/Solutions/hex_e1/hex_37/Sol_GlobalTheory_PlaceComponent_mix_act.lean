-- Prove2me | solution 1 for GlobalTheory.PlaceComponent.mix_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:20:45.590746+00:00
-- url     : https://prove2.me/submissions/4019f208-b029-4c55-a83a-d8f67abaa625

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_29.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryComponentAtPlaceLaws
import Theorems.hex_87.hex_77.Thm_GlobalTheory_PlaceComponent_mix_mul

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
theorem _root_.solution {A m n : Type} [CommRing A] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {b : A}
    (hb : b * b = b) (X : Matrix m m A) (w : Matrix m n A) (Y : Matrix n n A) :
    (b • X + (1 - b) • (1 : Matrix m m A)) * w * (b • Y + (1 - b) • (1 : Matrix n n A)) =
      b • (X * w * Y) + (1 - b) • w := by
  have e : w = b • w + (1 - b) • w := by rw [← add_smul, add_sub_cancel, one_smul]
  conv_lhs => rw [e]
  rw [mix_mul hb, mix_mul hb, Matrix.one_mul, Matrix.mul_one]
end GlobalTheory.PlaceComponent
