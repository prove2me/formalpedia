-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.gl_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:21:40.73188+00:00
-- url     : https://prove2.me/submissions/af7cd9ac-de36-41ce-8038-45d0d70113a8

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_c1.hex_a3.Thm_Formalism_UG_P_afsplit_inj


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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
namespace GlobalTheory.Mem.Col2.LevRead
theorem _root_.solution {a b : GL (Fin n) (AfE F E)} (h : ∀ v, bc (prV (E := E) v) a = bc (prV (E := E) v) b) : a = b := by
  apply Units.ext
  ext i j
  rw [← sub_eq_zero]
  refine afsplit_inj _ fun v => ?_
  rw [map_sub, sub_eq_zero]
  exact congrArg (fun x : GL (Fin n) (E ⊗[F] v.adicCompletion F) =>
    ((x : GL (Fin n) (E ⊗[F] v.adicCompletion F)) : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) i j) (h v)
end GlobalTheory.Mem.Col2.LevRead
