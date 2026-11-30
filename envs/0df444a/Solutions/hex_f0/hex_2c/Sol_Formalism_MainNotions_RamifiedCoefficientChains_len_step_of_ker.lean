-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.len_step_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:40:10.716065+00:00
-- url     : https://prove2.me/submissions/ea927d16-4538-4227-ab8a-754a1cda844e

import Mathlib
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  {Q : Type} [AddCommGroup Q] [Module O Q]
variable {M : Type} [AddCommGroup M] [Module O M]
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution (A B P : Submodule O M) (ob : ↥B →ₗ[O] Q)
    (hker : ∀ x : ↥B, ob x = 0 → (x : M) ∈ A) :
    Module.length O (↥B ⧸ (A ⊔ P).comap B.subtype) ≤ Module.length O Q := by
  have hle : LinearMap.ker ob ≤ (A ⊔ P).comap B.subtype := fun x hx =>
    Submodule.mem_comap.2 (Submodule.mem_sup_left (hker x (LinearMap.mem_ker.1 hx)))
  have h1 : Module.length O (↥B ⧸ (A ⊔ P).comap B.subtype) ≤ Module.length O (↥B ⧸ LinearMap.ker ob) :=
    Module.length_le_of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)
  have h2 : Module.length O (↥B ⧸ LinearMap.ker ob) ≤ Module.length O Q :=
    Module.length_le_of_injective ((LinearMap.range ob).subtype.comp ob.quotKerEquivRange.toLinearMap)
      ((Submodule.injective_subtype _).comp ob.quotKerEquivRange.injective)
  exact h1.trans h2
end Formalism.MainNotions.RamifiedCoefficientChains
