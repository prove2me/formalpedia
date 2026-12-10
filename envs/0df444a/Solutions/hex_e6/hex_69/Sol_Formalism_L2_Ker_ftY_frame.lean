-- Prove2me | solution 1 for Formalism.L2.Ker.ftY_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T04:46:20.974209+00:00
-- url     : https://prove2.me/submissions/5aeeed20-c24b-4761-8d85-81f1af01c749

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_36.hex_81.Thm_Formalism_L2_Ker_ybSet_diffQ
import Theorems.hex_25.hex_e7.Thm_Formalism_L2_Ker_ftY_moveQ
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_04.hex_61.Thm_Formalism_L2_Ker_coupling_index_scaled_mem_local
import Theorems.hex_52.hex_77.Thm_Formalism_L2_Ker_frsF_isFr
import Theorems.hex_cb.hex_e7.Thm_Formalism_L2_Ker_ftY_move2
import Theorems.hex_eb.hex_6b.Thm_Formalism_L2_Ker_representative_mem
import Theorems.hex_3e.hex_db.Thm_Formalism_L2_Ker_ybSet_props2
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (A : Amb X) (u : Pr.Word) (m2 : ℕ)
variable {u m2}
namespace Formalism.L2.Ker
theorem _root_.solution (hcst : cst.Ok) (hDQ : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → 2 * cst.M ≤ cst.D P)
    (w : rowSG Pr sel mu) (κ : ↥(GLint X.E (R.N (m2 + 1)) w.1))
    (p : ChPt (R := R) sel mu u (m2 + 1)) (Y : Set (Sp X.E (R.N (m2 + 1)))) (hYm : Y ∈ ybSet sel mu cst p.deco.1.N)
    (η : Sp X.E (R.N (m2 + 1)) →ₗ[X.E] X.E) (a : Sp X.E (R.N (m2 + 1))) (ha : a ∈ Y) :
    ftY sel mu cst w (η ∘ₗ κ.1.toLinearMap) (κ.1.symm ((frsF sel mu p w).symm a)) = ftY sel mu cst w η ((frsF sel mu p w).symm (repY Y)) := by
  have hFst : ∀ z, z ∈ localization₂ w.1.asIdeal p.deco.1.N → (frsF sel mu p w).symm z ∈ stdAt X.E (R.N (m2 + 1)) w.1 := by
    intro z hz
    apply (frsF_isFr sel mu p w _).1
    rw [LinearEquiv.apply_symm_apply]
    exact hz
  have hr0 : repY Y ∈ Y := representative_mem ⟨a, ha⟩
  by_cases hw : w.1 ∈ Pr.vGs
  · obtain ⟨-, hdiff, hqm⟩ := ybSet_props2 sel mu cst hYm w hw
    refine ftY_move2 sel mu cst hcst w hw κ _ _ _ ?_ ?_
    · rw [LinearEquiv.apply_symm_apply, ← map_sub]
      exact hFst _ (hdiff _ ha _ hr0)
    · rw [← LinearEquiv.map_smul]
      exact hFst _ (hqm _ hr0)
  · obtain ⟨-, hqm⟩ := coupling_index_scaled_mem_local sel mu cst hYm w hw
    refine ftY_moveQ sel mu cst hcst w hw (hDQ w hw) κ _ _ _ ?_ ?_
    · rw [LinearEquiv.apply_symm_apply, ← map_sub, ← LinearEquiv.map_smul]
      exact hFst _ (ybSet_diffQ sel mu cst hYm w hw _ ha _ hr0)
    · rw [← LinearEquiv.map_smul]
      exact hFst _ (hqm _ hr0)
end Formalism.L2.Ker
