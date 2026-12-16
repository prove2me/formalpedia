-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.QChi.NearWd.val_eq_of_congE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:34:38.842716+00:00
-- url     : https://prove2.me/submissions/7f490635-3ece-47ff-a178-e3c7fdbf2164

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValLtOfRedM
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_c6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NearPair
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepGroupCharacterInverseTypeAtLifts
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeFramesRightTranslateDifferIntegralGL
import Definitions.hex_33.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixCongruentOneAtPrimeInvOfPosDepth
import Definitions.hex_4b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixCongruentOneAtPrimeMulOfBoth
import Definitions.hex_32.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CongAtOfNearSame
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_DatumLaw_IsMul_int
import Theorems.hex_9c.hex_8c.Thm_GlobalTheory_Mem_Col2_AdT_chiInv_at_twist
import Theorems.hex_8d.hex_7e.Thm_GlobalTheory_Mem_Col2_AdT_chiInv_at_type
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_Mem_Col2_AdT_congE_refl
import Theorems.hex_ee.hex_b9.Thm_GlobalTheory_Mem_Col2_IdxEx_Rep_int
import Theorems.hex_cd.hex_3c.Thm_GlobalTheory_TopStep_redV_redGL
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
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
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.QChi GlobalTheory.Mem.Col2.QChi.NearWd
namespace GlobalTheory.Mem.Col2.QChi.NearWd
theorem _root_.solution {B : Base} {X : PreX B.toPre} (I : TC B X) (hOk : I.Ok) (a : I.ι) (j : ℕ) (hj : j < B.R.m) (b : (I.idx a).β j)
    (P : SBof I a) (g g' : Sp B.fields.E (B.R.N j) ≃ₗ[B.fields.E] Sp B.fields.E (B.R.N j)) (z z' : B.fields.K)
    (hz : GlobalTheory.TwU.MidLev (R := B.R) I.Ch I.sel (I.tup a) (I.cst a) j P ((I.idx a).h j b P) g z)
    (hz' : GlobalTheory.TwU.MidLev (R := B.R) I.Ch I.sel (I.tup a) (I.cst a) j P ((I.idx a).h j b P) g' z')
    (hgg : CongE P.1 ((I.cst a).D P) g' g) : z = z' := by
  classical
  have hL := hOk.idx_ok a
  obtain ⟨r, hr, hrx, rfl⟩ := hz
  obtain ⟨r', hr', hrx', rfl⟩ := hz'
  have hgC : g ∈ prCat (Pr := B.primes X) (R := B.R) (I.cst a).sharp j P.1 ((I.idx a).h j b P) := ⟨r, hr, hrx⟩
  have hgI : g ∈ Formalism.L2.Col.GLint B.fields.E (B.R.N j) P.1 := hL.int j b P hgC
  let G : ↥(Formalism.L2.Col.GLint B.fields.E (B.R.N j) P.1) := ⟨g, hgI⟩
  by_cases hP : P.1 ∈ (B.primes X).vGs
  · have hred : ∀ x ∈ stdAt B.fields.E (B.R.N j) P.1, redV P.1 (g x) = (GlobalTheory.TopStep.redGL _ P.1 G).1.mulVec (redV P.1 x) :=
      fun x hx => GlobalTheory.TopStep.redV_redGL G hx
    have hmem : GlobalTheory.TopStep.redGL _ P.1 G ∈ ((I.idx a).levG j b ⟨P.1, hP⟩).H :=
      (hL.grpG j b ⟨P.1, hP⟩ _).2 ⟨g, hgC, hred⟩
    have hκ : (GlobalTheory.TopStep.redGL _ P.1 G)⁻¹ ∈ ((I.idx a).levG j b ⟨P.1, hP⟩).H := inv_mem hmem
    have hred' : ∀ x ∈ stdAt B.fields.E (B.R.N j) P.1, redV P.1 (g x) = (((GlobalTheory.TopStep.redGL _ P.1 G)⁻¹)⁻¹).1.mulVec (redV P.1 x) := by
      intro x hx
      rw [inv_inv]
      exact hred x hx
    rw [chiInv_at_type I hOk a j b P hP g g r hr hrx _ hκ hred' (congE_refl _ _ _),
      chiInv_at_type I hOk a j b P hP g' g r' hr' hrx' _ hκ hred' hgg]
  · have hQ : P.1 ∈ I.Q a := (Finset.mem_union.mp P.2).resolve_left hP
    have hH : G ∈ ((I.idx a).levQ j b ⟨P.1, hQ⟩).H := by
      rw [hL.grpQ j b ⟨P.1, hQ⟩]
      exact Subgroup.mem_subgroupOf.2 hgC
    have hg1 : g = ((G⁻¹)⁻¹).1 := by rw [inv_inv]
    rw [chiInv_at_twist I hOk a j hj b P hQ g g r hr hrx G⁻¹ (inv_mem hH) hg1 (congE_refl _ _ _),
      chiInv_at_twist I hOk a j hj b P hQ g' g r' hr' hrx' G⁻¹ (inv_mem hH) hg1 hgg]
end GlobalTheory.Mem.Col2.QChi.NearWd
