-- Prove2me | solution 1 for Formalism.L2.fm_torsionFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:01:24.271618+00:00
-- url     : https://prove2.me/submissions/402d362d-62f8-42df-89e0-5fd2bc9f64b0

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}
variable (D : D7)
namespace Formalism.L2
theorem _root_.solution (i : D.ntw.Tw) (j : ℕ) (b : Bool) :
    Module.IsTorsionFree (D.ntw.O i) (D.nexp.Fm i j b) := by
  constructor
  intro r hr x y hxy
  have hne : algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hr.ne_zero
  have h2 : algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) r • x =
      algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) r • y := by
    rw [algebraMap_smul, algebraMap_smul]
    exact hxy
  exact smul_right_injective _ hne h2
end Formalism.L2
