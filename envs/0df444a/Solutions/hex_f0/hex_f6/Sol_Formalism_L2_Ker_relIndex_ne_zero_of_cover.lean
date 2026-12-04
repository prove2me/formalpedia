-- Prove2me | solution 1 for Formalism.L2.Ker.relIndex_ne_zero_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:44:50.000248+00:00
-- url     : https://prove2.me/submissions/18622492-3146-4d67-a9db-9479f31b7a33

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian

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
namespace Formalism.L2.Ker
theorem _root_.solution {G : Type} [AddCommGroup G] (H K : AddSubgroup G) (R : Set G) (hR : R.Finite)
    (h : ∀ x ∈ K, ∃ ρ ∈ R, x - ρ ∈ H) : H.relIndex K ≠ 0 := by
  classical
  have : Finite R := hR.to_subtype
  choose! ρ hρ hρH using h
  let f : K ⧸ H.addSubgroupOf K → R := fun q => ⟨ρ (Quotient.out q : K), hρ _ (Quotient.out q : K).2⟩
  have hf : Function.Injective f := by
    intro q q' hqq
    have h1 : ρ (Quotient.out q : K) = ρ (Quotient.out q' : K) := congrArg Subtype.val hqq
    have h2 := hρH _ (Quotient.out q : K).2
    have h3 := hρH _ (Quotient.out q' : K).2
    rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q', QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have h4 : ((-(Quotient.out q : K) + (Quotient.out q' : K) : K) : G)
        = ((Quotient.out q' : K) - ρ (Quotient.out q' : K)) - ((Quotient.out q : K) - ρ (Quotient.out q : K)) := by
      rw [h1]; push_cast; abel
    rw [h4]; exact H.sub_mem h3 h2
  have : Finite (K ⧸ H.addSubgroupOf K) := Finite.of_injective f hf
  exact AddSubgroup.index_ne_zero_of_finite
end Formalism.L2.Ker
