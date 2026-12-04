-- Prove2me | solution 1 for GlobalTheory.CondTieChoice.firstTwistFactor_tameGenerator_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:46:35.902138+00:00
-- url     : https://prove2.me/submissions/5e0f8f56-b5c7-45ac-b2c0-cc61b72f943f

import Mathlib
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_3c.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_VKEqOfFrac
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_d5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemZpowersOfTameGen
import Definitions.hex_c7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorRootSubOneLengthLeTameValue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.CondTieChoice
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {D : D7}
namespace GlobalTheory.CondTieChoice
theorem _root_.solution (i : D.nd.Loc) (v : HeightOneSpectrum (𝓞 D.host.E)) (hv : v ∈ D.nd.Q i) :
    D.ntw.chi1 (D.ntw.twOf i) (D.nd.j i) (D.ntw.twSide i) (D.nd.gam0 i v) = 1 := by
  have hl : D.ntw.l (D.ntw.twOf i) = D.nd.l i := D.ntw.twOf_l i
  have hvl : v ∉ placesOver D.host.E (D.nd.l i) := D.nd.SQ_l i v (Or.inr hv)
  have hvS : v ∉ D.nd.S i := fun h => Finset.disjoint_left.mp (D.nd.SQ_disj i) h hv
  refine D.ntw.twistCharacterFamily_unramified _ _ _ v (by rw [hl]; exact hvl) (fun k hk => ?_) (fun hp => ?_) _ (D.nd.plOm.2 v) _
    (D.nd.locNd_chebotarevPlace_mem i v)
  · apply hvS
    rw [D.nd.S_def]
    refine ⟨?_, hvl⟩
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
  · apply hvS
    rw [D.nd.S_def]
    refine ⟨Or.inr (Or.inr ?_), hvl⟩
    have h1 : v ∈ (D.ntw.pD (D.ntw.twOf i) : Set (HeightOneSpectrum (𝓞 D.host.E))) := hp
    rw [D.ntw.pD_eq, hl] at h1
    exact h1
end GlobalTheory.CondTieChoice
