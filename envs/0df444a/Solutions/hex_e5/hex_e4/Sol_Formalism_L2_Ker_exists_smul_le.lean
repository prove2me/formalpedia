-- Prove2me | solution 1 for Formalism.L2.Ker.exists_smul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:50:38.12678+00:00
-- url     : https://prove2.me/submissions/635d1a9e-1cd3-4907-96eb-e5bbb869fcf1

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_78.hex_29.Thm_Formalism_L2_Ker_exists_smul_mem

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
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace Formalism.L2.Ker
theorem _root_.solution (L₁ L : Submodule (𝓞 E) W) (h₁ : L₁.FG) (hL : Submodule.span E (L : Set W) = ⊤) :
    ∃ ν : 𝓞 E, ν ≠ 0 ∧ ∀ x ∈ L₁, ν • x ∈ L := by
  classical
  obtain ⟨G, hG⟩ := h₁
  choose cg hcg hcg' using fun y => exists_smul_mem L hL y
  refine ⟨∏ g ∈ G, cg g, Finset.prod_ne_zero_iff.2 (fun g _ => hcg g), ?_⟩
  have hle : L₁ ≤ L.comap ((∏ g ∈ G, cg g) • (LinearMap.id : W →ₗ[𝓞 E] W)) := by
    rw [← hG]
    apply Submodule.span_le.2
    intro g hg
    show (∏ g ∈ G, cg g) • g ∈ L
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem cg hg
    rw [hq, mul_comm, mul_smul]; exact L.smul_mem q (hcg' g)
  exact fun x hx => hle hx
end Formalism.L2.Ker
