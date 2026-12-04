-- Prove2me | solution 1 for Formalism.L2.Ker.TI.equiv_osmulW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:47:09.783684+00:00
-- url     : https://prove2.me/submissions/9a8be86d-9a70-4589-944f-313b3be3d589

import Mathlib
import Definitions.hex_75.hex_9d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_ConjHSymmApply
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_33.hex_e6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MemHalfBOEquiv
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul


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
theorem _root_.solution (φ : W ≃ₗ[E] W) (r : 𝓞 E) (x : W) : φ (r • x) = r • φ x := by
  rw [← algebraMap_smul E r x, map_smul, algebraMap_smul]
end Formalism.L2.Ker.TI
