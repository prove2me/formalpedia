-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.PerLaw.perIn_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:23.735596+00:00
-- url     : https://prove2.me/submissions/f6e97cb7-7bd5-4ba2-ae71-da41a81032ca

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_ae.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeNotMemOfMemQE
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Theorems.hex_68.hex_93.Thm_GlobalTheory_Mem_Col2_PerLaw_piT_notMem_Q
import Theorems.hex_f7.hex_86.Thm_GlobalTheory_Mem_Col2_PerLaw_til_deco
import Theorems.hex_9c.hex_0b.Thm_GlobalTheory_Mem_Col2_PerLaw_pref_m
import Theorems.hex_e9.hex_da.Thm_GlobalTheory_Mem_Col2_PerLaw_stX_ok
import Theorems.hex_81.hex_1e.Thm_Formalism_L2_Col_DecoSet_til_smul
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Col_decoFin_mem_of_mem_divs
import Theorems.hex_e7.hex_b6.Thm_Formalism_L2_Col_piT_dvd_of_mem
import Theorems.hex_bb.hex_15.Thm_Formalism_L2_Col_piT_notMem_vGs
import Theorems.hex_aa.hex_74.Thm_Formalism_L2_Col_toGLm_mulVec
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_02.hex_b6.Thm_GlobalTheory_Mem_Col2_chr_extTop
import Theorems.hex_86.hex_76.Thm_GlobalTheory_Mem_Col2_extTop_injective
import Theorems.hex_22.hex_e6.Thm_GlobalTheory_Mem_Col2_extUH_last
import Theorems.hex_4b.hex_f2.Thm_GlobalTheory_Mem_Col2_iniH_extUH
import Theorems.hex_d0.hex_f2.Thm_GlobalTheory_Mem_Col2_pref_prefRep
import Theorems.hex_59.hex_4a.Thm_GlobalTheory_Mem_Col2_tilF_extTop
import Theorems.hex_80.hex_c3.Thm_GlobalTheory_Mem_Col2_tilH_Lsh
import Theorems.hex_aa.hex_4a.Thm_GlobalTheory_Mem_Col2_topPt_val
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.PerLaw
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
set_option maxHeartbeats 1600000
namespace GlobalTheory.Mem.Col2.PerLaw
theorem _root_.solution (h : I.Ok) (u : B.Word) (a : I.ι) : (I.perIn u a).Ok where
  step := stX_ok a
  til_smul _ g p := Subtype.ext (Prod.ext
    (tilF_extTop I.Ch I.sel (I.tup a) (I.cst a) I.Ps (base_fields_primes_ok B X).2.1 u (piT_notMem_Q h u a) g p.1.1)
    (Set.image_empty _).symm)
  ext_inj _ := extTop_injective I.Ch I.sel (I.tup a) (I.cst a) I.Ps
  gam_ini _ g x := (congrArg (iniH (N_m_succ B.R)) (toGLm_mulVec (extUH (N_m_succ B.R) g.1).1 x)).trans
    ((iniH_extUH _ g.1 x).trans (toGLm_mulVec g.1.1 _).symm)
  gam_last _ g x := (congrFun (toGLm_mulVec (extUH (N_m_succ B.R) g.1).1 x) _).trans (extUH_last _ g.1 x)
  chr_ext _ g := chr_extTop I.Ch I.sel (I.tup a) (I.cst a) I.Ps g
  tz_ne := by
    have hPr := (base_fields_primes_ok B X).2.1
    show star (((B.primes X).piT u : 𝓞 B.fields.E) : B.fields.E) ≠ 0
    rw [star_ne_zero]
    intro h
    have h1 : (B.primes X).piT u = 0 := RingOfIntegers.ext h
    have h2 := hPr.piT_norm u
    rw [h1, zero_mul] at h2
    exact (hPr.T_prime u).ne_zero (by exact_mod_cast h2.symm)
  Lsh_til b p x := by
    have hPr := (base_fields_primes_ok B X).2.1
    show x ∈ ((I.perIn u a).til b p).1.1.deco.1.Lsh ↔ _
    rw [til_deco h u a b p]
    exact tilH_Lsh _ p.1.1.deco (conj_piT_notMem hPr u) (piT_notMem_vGs hPr u)
      (fun P => decoFin_mem_of_mem_divs P.2) (piT_dvd_of_mem (base_fields_primes_ok B X).1 hPr u) x
  rep_til b p := by
    obtain ⟨d, hd⟩ := (pref_m u a _ _).1 (@pref_prefRep _ _ _ ((I.stp0 u a B.R.m).actD _)
      (I.pref u a B.R.m (idxTop I.sel (I.tup a) (I.idx a))) ((I.perIn u a).til b p) ((pref_m u a _ _).2 ⟨p.1.1, rfl⟩))
    exact ⟨(), trivPt _ _ _ _ _ d, (topPt_val I.sel (I.tup a) (I.cst a) u _).symm.trans
      (congrArg (topPt I.sel (I.tup a) (I.cst a) u) hd)⟩
  H_idx _ := (inferInstance : (⊤ : Subgroup _).FiniteIndex)
  H_rat _ g := ⟨g, Subgroup.mem_top _, rfl⟩
end GlobalTheory.Mem.Col2.PerLaw
