-- Prove2me | solution 1 for Formalism.L2.Ker.loc_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:07:10.324641+00:00
-- url     : https://prove2.me/submissions/246ced23-6af5-419a-824e-582eb2441a68

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_87.hex_c4.Thm_Formalism_L2_Ker_primary_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace Formalism.L2.Ker
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (M M₀ : Submodule (𝓞 E) W) (ν : 𝓞 E) (hν : ν ≠ 0) (h : ∀ x ∈ M, ν • x ∈ M₀) {x : W}
    (hx : x ∈ localization₂ P.asIdeal M) : ∃ m ∈ M, x - m ∈ localization₂ P.asIdeal M₀ := by
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨k, hk⟩ := primary_pow P ν hν
  have hcop : IsCoprime (Ideal.span {s}) (P.asIdeal ^ k) := by
    apply IsCoprime.pow_right
    obtain ⟨y, i, hi, hyi⟩ := P.isMaximal.exists_inv hs
    exact Ideal.isCoprime_iff_exists.2 ⟨y * s, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self s), i, hi, hyi⟩
  obtain ⟨i, hi, j, hj, hij⟩ := Ideal.isCoprime_iff_exists.1 hcop
  obtain ⟨s', rfl⟩ := Ideal.mem_span_singleton'.1 hi
  refine ⟨s' • (s • x), M.smul_mem s' hsx, ?_⟩
  have e0 : s' • (s • x) + j • x = x := by rw [← mul_smul, ← add_smul, hij, one_smul]
  have e1 : x - s' • (s • x) = j • x := sub_eq_of_eq_add (by rw [add_comm]; exact e0.symm)
  rw [e1]
  obtain ⟨u, hu, r, hr⟩ := hk j hj
  refine ⟨u * s, P.asIdeal.primeCompl.mul_mem hu hs, ?_⟩
  have e2 : (u * s) • (j • x) = ν • (r • (s • x)) := by
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    linear_combination s * hr
  rw [e2]; exact h _ (M.smul_mem r hsx)
end Formalism.L2.Ker
