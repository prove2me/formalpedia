-- Prove2me | solution 1 for Formalism.L2.Ker.TI.mem_twO_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:39:49.34742+00:00
-- url     : https://prove2.me/submissions/740e7ed0-8b40-4e89-b375-90e457248082

import Mathlib
import Definitions.hex_75.hex_9d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_ConjHSymmApply
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_33.hex_e6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MemHalfBOEquiv
import Theorems.hex_71.hex_f6.Thm_Formalism_L2_Ker_TI_mem_localization_equiv
import Theorems.hex_7c.hex_f1.Thm_Formalism_L2_Ker_mem_twO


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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.TI
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace Formalism.L2.Ker.TI
theorem _root_.solution (φ : W ≃ₗ[E] W) {M M' : Submodule (𝓞 E) W} (hM : ∀ y, y ∈ M' ↔ φ.symm y ∈ M)
    (c : ℕ) (e : HeightOneSpectrum (𝓞 E) → ℤ) (y : W) : y ∈ twist₂ M' c e ↔ φ.symm y ∈ twist₂ M c e := by
  rw [mem_twO, mem_twO]
  refine forall_congr' fun Q => ?_
  rw [mem_localization_equiv φ hM Q, map_smul]
end Formalism.L2.Ker.TI
