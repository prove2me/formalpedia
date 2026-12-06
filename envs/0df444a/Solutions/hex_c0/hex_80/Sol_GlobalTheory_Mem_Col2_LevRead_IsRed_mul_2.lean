-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.LevRead.IsRed.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:45:23.77878+00:00
-- url     : https://prove2.me/submissions/d640b359-dcc7-4989-b23d-421e98ea91b2

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_c8.hex_ec.Thm_GlobalTheory_Mem_Col2_LevRead_hasRes_mul
import Theorems.hex_34.hex_cc.Thm_GlobalTheory_Mem_Col2_LevRead_hasRes_sum
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevRead
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
variable {F : Type} [Field F] [NumberField F] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Mem.Col2.LevRead
namespace IsRed
theorem _root_.solution {x y : GL (Fin n) (AfE F E)} {A B : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)} (h : IsRed P x A)
    (h' : IsRed P y B) : IsRed P (x * y) (A * B) := fun i j => by
  rw [Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  exact hasRes_sum _ fun l => by rw [map_mul]; exact hasRes_mul (h i l) (h' l j)
end IsRed
end GlobalTheory.Mem.Col2.LevRead
