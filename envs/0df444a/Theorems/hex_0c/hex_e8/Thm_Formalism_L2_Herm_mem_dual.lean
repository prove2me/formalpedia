-- Prove2me | Theorems.hex_0c.hex_e8.Thm_Formalism_L2_Herm_mem_dual
-- name    : Formalism.L2.Herm.mem_dual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:17:21.560513+00:00
-- url     : https://prove2.me/theorems/0ce8d999-6221-591c-919a-12a059d10879
-- title:
--   Herm: mem dual
-- statement:
--   The Herm construction uses the mem dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/CoordinateLatticeSelfDual.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/CoordinateLatticeSelfDual.lean#L32-L36

import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_68.hex_46.Def_Formalism_LocalToGlobal_HermitianColumns_CoordinateLatticeSelfDual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Herm
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.Herm.mem_dual (S : HSpace E) (L : Submodule (𝓞 E) S.V) (x : S.V) :
    x ∈ Formalism.HermitianLatticesTheory.dual S.hT L ↔ ∀ y ∈ L, S.hT y x ∈ (algebraMap (𝓞 E) E).range := by sorry
