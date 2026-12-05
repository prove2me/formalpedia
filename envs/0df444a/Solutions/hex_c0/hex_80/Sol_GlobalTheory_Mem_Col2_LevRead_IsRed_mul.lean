-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.IsRed.mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:50:34.740202+00:00
-- url     : https://prove2.me/submissions/b4d352fc-1b54-45f7-9523-eafe8d9f6ee5

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_c8.hex_ec.Thm_GlobalTheory_Mem_Col2_LevRead_hasRes_mul
import Theorems.hex_34.hex_cc.Thm_GlobalTheory_Mem_Col2_LevRead_hasRes_sum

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
theorem solution {x y : GL (Fin n) (AfE F E)} {A B : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)} (h : IsRed P x A)
    (h' : IsRed P y B) : IsRed P (x * y) (A * B) := by
  exact fun i j => by
    rw [Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    exact hasRes_sum _ fun l => by rw [map_mul]; exact hasRes_mul (h i l) (h' l j)
