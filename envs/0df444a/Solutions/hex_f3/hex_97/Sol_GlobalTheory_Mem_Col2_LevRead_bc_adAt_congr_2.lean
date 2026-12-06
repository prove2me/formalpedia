-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.LevRead.bc_adAt_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:44:07.778485+00:00
-- url     : https://prove2.me/submissions/2f86a09f-aa3d-4063-8793-9374443124ba

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_3a.hex_3b.Thm_GlobalTheory_Mem_Col2_LevRead_adAt_congr
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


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
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)} (hP : P.under (𝓞 F) = v)
    {a b : GL (Fin n) (AfE F E)} (h : bc (prV (E := E) v) a = bc (prV (E := E) v) b) (i j : Fin n) :
    adAt F P ((a : Matrix (Fin n) (Fin n) (AfE F E)) i j) = adAt F P ((b : Matrix (Fin n) (Fin n) (AfE F E)) i j) :=
  adAt_congr hP (congrArg (fun x : GL (Fin n) (E ⊗[F] v.adicCompletion F) =>
    ((x : GL (Fin n) (E ⊗[F] v.adicCompletion F)) : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) i j) h)
end GlobalTheory.Mem.Col2.LevRead
