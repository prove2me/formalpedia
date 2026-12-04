-- Prove2me | solution 1 for Formalism.L2.NTwTied.S0_contains_record_minimum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:21:52.301414+00:00
-- url     : https://prove2.me/submissions/2101415a-2a64-4fcb-af99-f0ca7a4a3d10

import Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.TwC Polynomial
open scoped TensorProduct NNReal
open Formalism Formalism.L2
namespace Formalism.L2
namespace NTwTied
theorem _root_.solution {D : D7} {F : TwFrame D} (T : NTwTied D F) (i : D.ntw.Tw) :
    placesOver D.host.E (D.ntw.l i) ∪ (⋃ k, placesOver D.host.E (D.host.g k)) ∪ ↑(D.ntw.pD i) ⊆ ↑(D.ntw.S0 i) := by
  have hpD := D.ntw.pD_eq i
  rw [T.ringSpec_excludedPlaces_eq i]
  rintro P ((hP | hP) | hP)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hP)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hP)))
  · rw [hpD] at hP
    split_ifs at hP
    · exact Or.inl (Or.inr hP)
    · exact Or.inl (Or.inl (Or.inr hP))
end NTwTied
end Formalism.L2
