-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.vBB_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:42:19.262302+00:00
-- url     : https://prove2.me/submissions/a4d31561-8b93-4d72-9a41-18dc42331ec3

import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Theorems.hex_40.hex_72.Thm_Formalism_MainNotions_TestSideWords_vBB_le_coeff
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_eb.hex_aa.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_add_ge_min


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ : Type}
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (S : UniformizedDVR p O) (F G : MvPolynomial σ (KK O)) :
    min (vBB (O := O) p F) (vBB (O := O) p G) ≤ vBB (O := O) p (F + G) := by
  have key : ∀ m ∈ (F + G).support, min (vBB (O := O) p F) (vBB (O := O) p G) ≤
      vK (O := O) p ((F + G).coeff m) + (((padicValNat p (expFact m) : ℚ) / 2 : ℚ) : WithTop ℚ) := by
    intro m _
    have h1 := vBB_le_coeff (p := p) (O := O) F m
    have h2 := vBB_le_coeff (p := p) (O := O) G m
    have hv := Formalism.MainNotions.G.GLWeightTheory.valuation_add_ge_min p (F.coeff m) (G.coeff m)
    rw [MvPolynomial.coeff_add]
    calc min (vBB (O := O) p F) (vBB (O := O) p G)
        ≤ min (vK p (F.coeff m) + (((padicValNat p (expFact m) : ℚ) / 2 : ℚ) : WithTop ℚ))
            (vK p (G.coeff m) + (((padicValNat p (expFact m) : ℚ) / 2 : ℚ) : WithTop ℚ)) := min_le_min h1 h2
      _ = min (vK p (F.coeff m)) (vK p (G.coeff m)) + (((padicValNat p (expFact m) : ℚ) / 2 : ℚ) : WithTop ℚ) :=
          min_add_add_right _ _ _
      _ ≤ vK p (F.coeff m + G.coeff m) + (((padicValNat p (expFact m) : ℚ) / 2 : ℚ) : WithTop ℚ) :=
          add_le_add hv le_rfl
  unfold vBB
  exact Finset.le_inf key
end Formalism.MainNotions.TestSideWords
