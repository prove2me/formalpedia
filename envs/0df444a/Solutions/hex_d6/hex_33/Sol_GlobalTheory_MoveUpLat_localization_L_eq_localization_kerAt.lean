-- Prove2me | solution 1 for GlobalTheory.MoveUpLat.localization_L_eq_localization_kerAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:27:51.654121+00:00
-- url     : https://prove2.me/submissions/eb9d04bf-7b17-4ee8-87be-88b93d78719c

import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_29.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNotMemConjMem
import Theorems.hex_a5.hex_d1.Thm_Formalism_L2_Col_Deco_Ok_mem_locP_L
import Theorems.hex_63.hex_57.Thm_GlobalTheory_CharVal_MaxV_mem_locP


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
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (P : ST) :
    Formalism.HermitianLatticesTheory.localization₂ P.1.asIdeal d.L = Formalism.HermitianLatticesTheory.localization₂ P.1.asIdeal (d.kerAt P) := by
  ext y
  rw [hd.mem_locP_L]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s, hs, hsy⟩ := (mem_locP _ _ _).1 h1
    refine (mem_locP _ _ _).2 ⟨s, hs, (hd.mem_kerAt P _).2 ⟨hsy, ?_⟩⟩
    rw [hd.f_smul P s y h1, h2, mul_zero]
  · intro h
    obtain ⟨s, hs, hsy⟩ := (mem_locP _ _ _).1 h
    obtain ⟨h1, h2⟩ := (hd.mem_kerAt P _).1 hsy
    have hy : y ∈ d.at P.1 := (mem_locP _ _ _).2 ⟨s, hs, h1⟩
    refine ⟨hy, ?_⟩
    rw [hd.f_smul P s y hy] at h2
    exact (mul_eq_zero.1 h2).resolve_left (mk_ne_zero hs)
end GlobalTheory.MoveUpLat
