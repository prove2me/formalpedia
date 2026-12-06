-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.LevRead.isRed_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:44:13.538255+00:00
-- url     : https://prove2.me/submissions/8ed19403-68e3-42df-977f-0afed601b85a

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_c5.hex_47.Thm_GlobalTheory_Mem_Col2_LevRead_hasRes_zero
import Theorems.hex_ef.hex_4a.Thm_GlobalTheory_Mem_Col2_LevRead_hasRes_one
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
theorem _root_.solution : IsRed P (1 : GL (Fin n) (AfE F E)) 1 := fun i j => by
  rw [Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · rw [map_one]; exact hasRes_one
  · rw [map_zero]; exact hasRes_zero
end GlobalTheory.Mem.Col2.LevRead
