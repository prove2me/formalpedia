-- Prove2me | solution 1 for Formalism.L2.Col.clW_xiLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:37:55.124637+00:00
-- url     : https://prove2.me/submissions/0e6936b9-74d7-4646-bb29-16087788abee

import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_40.hex_d2.Def_Formalism_LocalToGlobal_Columns_ChainTwTop
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Theorems.hex_49.hex_42.Thm_Formalism_L2_Col_clW_bridge
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_58.hex_b4.Thm_Formalism_L2_Col_clX_unitV_inv
import Theorems.hex_eb.hex_eb.Thm_Formalism_L2_Col_clX_unitV_ne
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_d2.hex_fd.Thm_Formalism_L2_Ker_intAt_det
import Theorems.hex_32.hex_b7.Thm_Formalism_L2_Ker_intAt_det_inv
import Theorems.hex_7a.hex_a4.Thm_Formalism_L2_Ker_isUnit_reduction_of_integralAt_inv
import Theorems.hex_08.hex_70.Thm_Formalism_L2_Ker_unitV_inv
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hok : L.Ok Ch sel mu cst G m2) (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (hs : cst.sharp = true)
    (hone : ∀ j, j ≤ m2 + 1 → ∀ (b : L.β j) (P : rowSG Pr sel mu), P.1 ∈ Pr.vGs → L.h j b P = 1) (hXi : ∀ i, i < m2 → FirstUnfoldingJInvarianceLaw Ch sel mu cst i) :
    ∀ i, i < m2 → ∀ (al : L.β i) (be : L.β (i + 1)), XiLaw Ch sel mu cst L i al be := by
  intro i hi al be P hP h h' κ κ' hκ hκ' y
  have hal := hone i (by omega) al P hP
  have hbe := hone (i + 1) (by omega) be P hP
  obtain ⟨hJ, hlam⟩ := clW_bridge hok hX hPr hCh hs (j := i) (by omega) al ⟨P.1, hP⟩ hal h⁻¹ κ.1 κ.2
    (fun x hx => by rw [hκ x hx]; rfl)
  obtain ⟨hJ', -⟩ := clW_bridge hok hX hPr hCh hs (j := i + 1) (by omega) be ⟨P.1, hP⟩ hbe h'⁻¹ κ'.1 κ'.2
    (fun x hx => by rw [hκ' x hx]; rfl)
  have hκs : κ'.1.symm ∈ GLint X.E (R.N (i + 1)) P.1 := (GLint X.E (R.N (i + 1)) P.1).inv_mem κ'.2
  obtain ⟨-, hlam'⟩ := clW_bridge hok hX hPr hCh hs (j := i + 1) (by omega) be ⟨P.1, hP⟩ hbe h' κ'.1.symm hκs
    (fun x hx => by
      have hy : κ'.1.symm x ∈ stdAt X.E (R.N (i + 1)) P.1 := (hκs x).2 hx
      have e := hκ' _ hy
      rw [LinearEquiv.apply_symm_apply] at e
      rw [e, Matrix.mulVec_mulVec]
      have hm1 : (h'.1.1 : Matrix (Fin (R.N (i + 1))) (Fin (R.N (i + 1))) (𝓞 X.E ⧸ P.1.asIdeal)) * (h'.1⁻¹).1 = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hm1, Matrix.one_mulVec])
  have hE := hXi i hi P hP κ.1 κ'.1 κ.2 κ'.2 hJ hJ' y
  have hXiAt : ∀ x, XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) x =
      (Loc.volN X.K (Loc.Cbe (Jat (Pr := Pr) cst.sharp (i + 1) P.1) 1)
        (Loc.N1 X.E (R.N (i + 1)) (cOf R (i + 1)) ⊓ stabL X.E _ (lamYat (Pr := Pr) (i + 1) P.1)))⁻¹ * E1at Ch sel mu cst i P 1 1 x := by
    intro x
    unfold XiAt
    rw [hal, hbe]
  rw [hXiAt, hXiAt, hE]

  have hd := intAt_det κ.1 κ.2
  have hd' := intAt_det_inv κ.1 κ.2
  have hd0 : ((LinearEquiv.det κ.1 : X.Eˣ) : X.E) ≠ 0 := Units.ne_zero _
  have he := intAt_det κ'.1 κ'.2
  have he' := intAt_det_inv κ'.1 κ'.2
  have he0 : ((LinearEquiv.det κ'.1 : X.Eˣ) : X.E) ≠ 0 := Units.ne_zero _
  have hu := clX_unitV_ne (chiP Ch P.1 i) (isUnit_reduction_of_integralAt_inv hd hd' hd0)
  have hv := clX_unitV_ne (chiP Ch P.1 i) (isUnit_reduction_of_integralAt_inv he he' he0)
  have hsymm : ((LinearEquiv.det κ'.1.symm : X.Eˣ) : X.E) = ((LinearEquiv.det κ'.1 : X.Eˣ) : X.E)⁻¹ := by
    rw [LinearEquiv.det_symm]
    try rw [map_inv]
    rw [Units.val_inv_eq_inv_val]
  have hS : rhoS Ch sel mu i P ((LinearEquiv.det κ.1 : X.Eˣ) : X.E) = LocE.unitV (chiP Ch P.1 i) ((LinearEquiv.det κ.1 : X.Eˣ) : X.E) := by
    unfold rhoS
    rw [if_pos hP]
  have hT : rhoT Ch sel mu i P ((LinearEquiv.det κ'.1 : X.Eˣ) : X.E) =
      (LocE.unitV (chiP Ch P.1 i) ((LinearEquiv.det κ'.1 : X.Eˣ) : X.E))⁻¹ := by
    unfold rhoT
    rw [if_pos hP, unitV_inv]
  rw [hS, hT, hsymm, clX_unitV_inv _ he he' he0, hlam, hlam', map_inv, Units.val_inv_eq_inv_val]
  field_simp
end Formalism.L2.Col
