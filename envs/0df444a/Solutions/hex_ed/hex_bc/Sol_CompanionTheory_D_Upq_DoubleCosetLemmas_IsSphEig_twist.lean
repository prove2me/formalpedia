-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.IsSphEig.twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:53:07.492225+00:00
-- url     : https://prove2.me/submissions/8822402d-fd5f-41d4-9e4e-5151306080c2

import Definitions.hex_14.hex_8c.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterCongrOfTame
import Definitions.hex_43.hex_fa.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_NeZeroOfIsUnifV
import Theorems.hex_18.hex_6a.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_heckeVec_twDet
import Theorems.hex_25.hex_d3.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_nu_det_of_mem
import Theorems.hex_65.hex_b2.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_isSatVecGL_twDet
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
variable {ν : (Cv v)ˣ →* ℂˣ} {z : ℂˣ}
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
namespace IsSphEig
theorem _root_.solution (hν : ¬ IsRam v ν)
    (hz : ∀ ϖ : (Cv v)ˣ, IsUnifV K v (ϖ : Cv v) → ν ϖ = z) {B : Multiset ℂˣ}
    {m : GL (Fin n) (Cv v)} {lam : ℂ} (h : IsSphEig v B m lam) :
    IsSphEig v (B.map (z * ·)) m (((ν (GeneralLinearGroup.det m) : ℂˣ) : ℂ) * lam) := by
  obtain ⟨V₀, _, _, ρ, x, hx, he⟩ := h
  refine ⟨V₀, _, _, twDet ν ρ, x, isSatVecGL_twDet hν hz hx, ?_⟩
  rw [heckeVec_twDet ν ρ _ (c := ((ν (GeneralLinearGroup.det m) : ℂˣ) : ℂ)), he, smul_smul]
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.1 (Set.mem_of_indicator_ne_zero hg)
  rw [map_mul, map_mul, map_mul, map_mul, nu_det_of_mem hν ha, nu_det_of_mem hν hb, one_mul, mul_one]
end IsSphEig
end CompanionTheory.D.Upq.DoubleCosetLemmas
