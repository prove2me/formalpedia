-- Prove2me | solution 1 for GlobalTheory.StdHarm.std_unimod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:35:40.626918+00:00
-- url     : https://prove2.me/submissions/3cdb68bd-3944-4eb7-9fd0-4e97f961537a

import Mathlib
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyUnimodularStatement
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Theorems.hex_5c.hex_90.Thm_GlobalTheory_StdHarm_mem_std
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_StdHarm_single_mem_std
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_Harm_letterEquiv_symm_xVar
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_Harm_letterEquiv_symm_yVar
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_xVar
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_yVar
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.pairingMatrix_apply



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.StdHarm
open MvPolynomial
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
namespace GlobalTheory.StdHarm
theorem _root_.solution (n : ℕ) : (⟨stdLat E n⟩ : GenLat E n).Unimod := by
  have hc (x : E) (hx : IsIntegral ℤ x) : IsIntegral ℤ (IsCMField.complexConj E x) :=
    hx.map_of_comp_eq (RingHom.id ℤ) (IsCMField.complexConj E : E →+* E) (RingHom.ext_int _ _)
  intro v
  constructor
  · intro hv w hw
    have h : IsIntegral ℤ (∑ j, IsCMField.complexConj E (v j) * w j) :=
      IsIntegral.sum _ fun j _ => (hc _ ((mem_std v).1 hv j)).mul ((mem_std w).1 hw j)
    exact ⟨⟨_, h⟩, rfl⟩
  · intro h
    refine (mem_std v).2 fun j => ?_
    obtain ⟨y, hy⟩ := h _ (single_mem_std j)
    have h1 : IsCMField.complexConj E (v j) = algebraMap (𝓞 E) E y := by
      rw [hy]
      simp [Pi.single_apply]
    have h2 := hc _ y.isIntegral_coe
    rwa [← h1, IsCMField.complexConj_apply_apply] at h2
end GlobalTheory.StdHarm
