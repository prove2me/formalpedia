-- Prove2me | solution 1 for Formalism.L2.Col.card_subspaces_cofinrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:55:08.740212+00:00
-- url     : https://prove2.me/submissions/805bf1f1-76d5-4483-b44c-d23a45e28850

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Theorems.hex_88.hex_f2.Thm_Formalism_L2_Col_card_subspaces_finrank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]
namespace Formalism.L2.Col
theorem _root_.solution (i : ℕ) :
    Nat.card {W : Submodule K V // finrank K (V ⧸ W) = i} = gaussBin (Fintype.card K) (finrank K V) i := by
  haveI : FiniteDimensional K V := Module.Finite.of_finite
  haveI : Finite (Module.Dual K V) := Module.finite_of_finite K
  have hW : ∀ W : Submodule K V, finrank K (V ⧸ W) = finrank K W.dualAnnihilator := fun W => by
    rw [← (Submodule.dualQuotEquivDualAnnihilator W).finrank_eq, Subspace.dual_finrank_eq]
  have e : {W : Submodule K V // finrank K (V ⧸ W) = i} ≃
      {U : Submodule K (Module.Dual K V) // finrank K U = i} :=
    { toFun := fun W => ⟨W.1.dualAnnihilator, by rw [← hW, W.2]⟩
      invFun := fun U => ⟨U.1.dualCoannihilator, by
        rw [hW, Subspace.dualCoannihilator_dualAnnihilator_eq, U.2]⟩
      left_inv := fun W => Subtype.ext Subspace.dualAnnihilator_dualCoannihilator_eq
      right_inv := fun U => Subtype.ext Subspace.dualCoannihilator_dualAnnihilator_eq }
  rw [Nat.card_congr e, card_subspaces_finrank, Subspace.dual_finrank_eq]
end Formalism.L2.Col
