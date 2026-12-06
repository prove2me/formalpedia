-- Prove2me | solution 1 for PositivityTheory.ThK.vacuum_eigenline_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:41.533157+00:00
-- url     : https://prove2.me/submissions/af7b7f34-a158-4451-b712-82a31f1ad493

import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_f1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_CyclicAndLine
import Definitions.hex_32.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DualNumberGraphFiltrationIsotropicOfSkew
import Definitions.hex_cd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_LocallyCompactOfGoodChar
import Definitions.hex_7a.hex_2c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Vaceigen
import Theorems.hex_f7.hex_2e.Thm_PositivityTheory_ThK_Vac_hTens_mul
import Theorems.hex_2b.hex_f1.Thm_PositivityTheory_ThK_Vac_latAtV_mul
import Theorems.hex_1f.hex_d9.Thm_PositivityTheory_ThK_Vac_local_line
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_3d.hex_4f.Thm_GlobalTheory_LatVac_latAtV_at_stable
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5c.hex_3b.Thm_GlobalTheory_VacBridge_rho_acts_locCo
import Theorems.hex_cd.hex_60.Thm_PositivityTheory_ThK_Vac_mem_latAtV
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.LatVac
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Vac
namespace PositivityTheory.ThK
theorem _root_.solution : LocRepEx → VacEigen := by
  intro hA F E _ _ _ _ _ σ n d B X W M om P v k hk
  obtain ⟨ω, ρ, L⟩ := hA F E σ n d B X W M om P v
  obtain ⟨r, s, hX⟩ := P.herm
  obtain ⟨r', s', hW⟩ := P.skew
  obtain ⟨hs, h0, θ, -, hθ⟩ := P.good.vac v
  have m1 : mat (1 : UA σ X.J) = 1 := rfl
  have o1 : (1 : UA σ X.J) ∈ UAt σ X (evFin F v) := fun u _ => by rw [m1, sub_self, smul_zero]
  have hAt := (latAtV_at_stable X W v).1
  have hρ : ∀ γ ∈ latAtV X W v, ∀ φ ∈ SB _, schr (psiAt B.ψ v) (locCo M.co v γ) φ = ρ γ φ := fun γ hγ φ hφ =>
    (L.actsH γ (hAt γ hγ) φ hφ _).1 (GlobalTheory.VacBridge.rho_acts_locCo M.co B.ψ v γ (hAt γ hγ) φ)
  have hv := fun γ hγ => (L.actsH γ (hAt γ hγ) _ hs _).1 (hθ γ hγ)
  have hs' := L.pres 1 o1 k hk.1 _ hs
  obtain ⟨c, hc⟩ := local_line M.co P.base.std v (latAtV X W v) hAt (fun z hz h => mem_latAtV P.base hX hW v hz h) _ hs hs' h0
    (fun γ hγ => (hρ γ hγ _ hs).trans (hv γ hγ).symm) fun γ hγ => by
      have hγ' := latAtV_mul (fun y hy => (hk.2 y hy).2) hγ
      have e : γ * (mat k⁻¹)ᵀ * (mat k)ᵀ = γ := by
        have : mat k * mat k⁻¹ = 1 := k.1.mul_inv
        rw [Matrix.mul_assoc, ← Matrix.transpose_mul, this, Matrix.transpose_one, Matrix.mul_one]
      have h := L.impl 1 o1 k hk.1 _ (hAt _ hγ') _ hs
      rw [m1, Matrix.one_mul, e, ← hv _ hγ', map_smul] at h
      rw [hρ γ hγ _ hs', ← h, symp, symp, hTens_mul (cA σ) _ (k := mat k⁻¹) (k⁻¹).2]
  exact ⟨c, (L.acts 1 o1 k hk.1 _ hs _).2 hc.symm⟩
end PositivityTheory.ThK
