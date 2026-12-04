-- Prove2me | solution 1 for GlobalTheory.MoveUpLat.localization_dual_L_eq_localization_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:20:23.255486+00:00
-- url     : https://prove2.me/submissions/772ab864-7c1c-4db8-bc84-99e154917787

import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_29.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNotMemConjMem
import Theorems.hex_ec.hex_cf.Thm_GlobalTheory_MoveUpLat_localization_le_localization_of_le
import Theorems.hex_f9.hex_4b.Thm_GlobalTheory_MoveUpLat_exists_notMem_conj_mem
import Theorems.hex_25.hex_bc.Thm_Formalism_L2_Col_Deco_Ok_N_le_Lsh
import Theorems.hex_61.hex_ca.Thm_Formalism_L2_Col_Deco_Ok_smul_Lsh_mem_N
import Theorems.hex_5a.hex_e8.Thm_GlobalTheory_TransLoc_localization_le_of_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MoveUpLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.MoveUpLat
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (P : ST) (hP : MoveHyp ST SG P) :
    Formalism.HermitianLatticesTheory.localization₂ P.1.asIdeal (Formalism.HermitianLatticesTheory.dual (hStd E n) d.L) = Formalism.HermitianLatticesTheory.localization₂ P.1.asIdeal d.N := by
  obtain ⟨a, ha, haQ⟩ := exists_notMem_conj_mem P hP
  exact le_antisymm (localization_le_of_smul_mem ha fun y hy => hd.smul_Lsh_mem_N haQ hy)
    (localization_le_localization_of_le P.1 hd.N_le_Lsh)
end GlobalTheory.MoveUpLat
