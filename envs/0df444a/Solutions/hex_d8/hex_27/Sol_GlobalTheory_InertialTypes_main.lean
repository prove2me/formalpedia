-- Prove2me | solution 1 for GlobalTheory.InertialTypes.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T14:48:56.366103+00:00
-- url     : https://prove2.me/submissions/f421e662-62a9-4cd5-ac48-28fb41c1aadd

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_d0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalParameterLawsOfWeilDeligneIdentification
import Definitions.hex_4e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParameterMonodromyZeroOfUnramified
import Definitions.hex_5a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharPolLpCharOfUnr
import Definitions.hex_20.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemPlacesOverOfNeAlt
import Theorems.hex_4d.hex_40.Thm_GlobalTheory_InertialTypes_not_mem_placesOver_of_ne
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_58.hex_94.Thm_GlobalTheory_RowLaws_main
import Theorems.hex_43.hex_b2.Thm_GlobalTheory_SplitRead_BlockParam_split_param
import Theorems.hex_fc.hex_ef.Thm_GlobalTheory_TameType_inertialType_of_tame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
open GlobalTheory GlobalTheory.InertialTypes
namespace GlobalTheory.InertialTypes
theorem _root_.solution : ∀ (D : D7) (T : WDTie D.nd D.naut) (S : Reading T), TameSplitAll D.host.E → BlockSplitAll D.host.E → Laws S → SuppLaws S → ChiIne D.nd D.naut → (∀ i w hw, (w ∈ D.nd.Q i ∨ (w ∈ D.nd.S i ∧ ∀ k, w ∉ placesOver D.host.E (D.host.g k))) → TypeTame S i w hw) → (∀ i w hw, (w ∈ D.nd.S i ∨ w ∈ D.nd.Q i) → TypeBlock S i w hw) → Formalism.MainNotions.SumRepresentations.ArchimedeanSignatureMatching D := by
  intro D T S hTS hBS hL hS hchi hT hB
  refine ⟨fun i P w hSQ hc => ?_, fun i P w hwS _ _ hm => ?_, (GlobalTheory.RowLaws.main _ _ _ _ _ T).2.2⟩
  · have hw := D.nd.SQ_split i w hSQ
    refine GlobalTheory.TameType.inertialType_of_tame _ _ _ _ _ T S i w hw hTS hL (hT i w hw ?_)
      (hchi i w (D.nd.SQ_l i w hSQ)) P
    by_cases hQ : w ∈ D.nd.Q i
    · exact Or.inl hQ
    · refine Or.inr ⟨hSQ.resolve_right hQ, fun k => ?_⟩
      rcases (hc.resolve_left hQ).2 with h | ⟨-, h⟩
      · exact not_mem_placesOver_of_ne D.host.pde_prime (D.host.g_prime k) (D.host.pde_ne_g k).1 h
      · exact not_mem_placesOver_of_ne D.host.pde'_prime (D.host.g_prime k) (D.host.pde_ne_g k).2 h
  · have hw := D.nd.SQ_split i w (Or.inl hwS)
    exact GlobalTheory.SplitRead.BlockParam.split_param _ _ _ _ _ T S i w hw hBS hL hS (hB i w hw (Or.inl hwS))
      (hchi i w (D.nd.SQ_l i w (Or.inl hwS))) P hm
end GlobalTheory.InertialTypes
