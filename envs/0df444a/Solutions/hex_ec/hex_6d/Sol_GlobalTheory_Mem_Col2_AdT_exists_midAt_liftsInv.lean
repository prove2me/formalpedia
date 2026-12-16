-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.exists_midAt_liftsInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:10:22.051038+00:00
-- url     : https://prove2.me/submissions/e8084b88-04e1-4d5c-860b-3db1cd92b0b6

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_88.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMiddleStepLevelInverseLifts
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_DatumLaw_IsMul_int
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_ee.hex_b9.Thm_GlobalTheory_Mem_Col2_IdxEx_Rep_int
import Theorems.hex_95.hex_ef.Thm_GlobalTheory_Mem_Col2_Idx_of_get
import Theorems.hex_f4.hex_c2.Thm_GlobalTheory_Mem_Col2_TC_Q_notMem_of_ok
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT
namespace GlobalTheory.Mem.Col2.AdT
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (u : B.Word) (a : I.ι) (i : ℕ) (hi : i < B.R.m) (b : (I.stp u a i).β) (κ : (I.stp u a i).G b) (P : SBof I a), ∃ g z, MidAt I hi b P g z ∧ LiftsInv I κ P g := by
  intro B X I hOk u a i hi b κ P
  have hL := hOk.idx_ok a
  obtain ⟨al, rfl⟩ : ∃ al, b = Idx.of al hi := ⟨_, (Idx.of_get b hi _).symm⟩
  by_cases hP : P.1 ∈ (B.primes X).vGs
  · have hm : κ.2.1.1 ⟨P.1, hP⟩ ∈ ((I.idx a).levG i al ⟨P.1, hP⟩).H := κ.2.1.2 ⟨P.1, hP⟩ trivial
    obtain ⟨g, hg, hred⟩ := (hL.grpG i al ⟨P.1, hP⟩ _).1 (inv_mem hm)
    obtain ⟨z, hz⟩ := (GlobalTheory.TwU.exists_midLev_iff (R := B.R) I.Ch I.sel (I.tup a) (I.cst a) i P _ g).2 hg
    exact ⟨g, z, hz, hL.int i al P hg, fun _ => hred, fun h => absurd hP (Q_notMem_of_ok hOk a _ h)⟩
  · have hP' : P.1 ∈ I.Q a := (@Finset.mem_union _ (Classical.decEq _) _ _ _).1 P.2 |>.resolve_left hP
    have hm : κ.2.2.1 ⟨P.1, hP'⟩ ∈ ((I.idx a).levQ i al ⟨P.1, hP'⟩).H := κ.2.2.2 ⟨P.1, hP'⟩ trivial
    have h3 := inv_mem hm
    rw [hL.grpQ, Subgroup.mem_subgroupOf] at h3
    obtain ⟨z, hz⟩ := (GlobalTheory.TwU.exists_midLev_iff (R := B.R) I.Ch I.sel (I.tup a) (I.cst a) i P _ _).2 h3
    exact ⟨_, z, hz, ((κ.2.2.1 ⟨P.1, hP'⟩)⁻¹).2, fun h => absurd h hP, fun _ => rfl⟩
end GlobalTheory.Mem.Col2.AdT
