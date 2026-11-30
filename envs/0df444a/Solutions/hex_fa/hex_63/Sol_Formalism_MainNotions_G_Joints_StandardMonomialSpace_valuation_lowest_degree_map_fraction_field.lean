-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.valuation_lowest_degree_map_fraction_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:17:50.693626+00:00
-- url     : https://prove2.me/submissions/ecd8913b-1cff-40bc-82f2-6712e4152c2b

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_2a.hex_3d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_valS_map
import Theorems.hex_5f.hex_82.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lowest_degree_map_of_injective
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] (ι : Type) (n : ℕ) [NeZero n] (LL : Letters ι)
    (S : Set ι) (A : MvPolynomial (ι × Fin n) O) :
    valS LL S (MvPolynomial.map (algebraMap O (KK O)) A) = valS LL S A ∧
      lam1S LL S (MvPolynomial.map (algebraMap O (KK O)) A) = lam1S LL S A :=
  ⟨valS_map _ (IsFractionRing.injective O (KK O)) LL S A, lowest_degree_map_of_injective _ (IsFractionRing.injective O (KK O)) LL S A⟩
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
