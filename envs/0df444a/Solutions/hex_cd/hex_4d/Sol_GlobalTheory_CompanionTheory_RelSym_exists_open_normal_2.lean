-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RelSym.exists_open_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:47:15.630682+00:00
-- url     : https://prove2.me/submissions/cf1735ee-7ccb-4991-a9c3-83d83e1388f3

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
import Definitions.hex_fd.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationSymmetry
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelSym
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.WeilDeligne LocalGlobalAboveLAlt
open scoped commutatorElement
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.CompanionTheory.RelSym
theorem _root_.solution (S : Set ↥(Ine (F := E) A)) (hS : IsOpen S) (h1 : 1 ∈ S) :
    ∃ N : Subgroup (G E Ω), N.Normal ∧ IsOpen (N : Set (G E Ω)) ∧
      ∀ s : ↥(Ine (F := E) A), s.1 ∈ N → s ∈ S := by
  have : IsGalois E Ω := IsAlgClosure.isGalois E Ω
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hS
  have hm : O ∈ nhds (1 : G E Ω) := hO.mem_nhds h1
  obtain ⟨L, hfd, hn, hL⟩ := (krullTopology_mem_nhds_one_iff_of_normal E Ω O).mp hm
  have hg : IsGalois E L := {}
  exact ⟨L.fixingSubgroup, (InfiniteGalois.normal_iff_isGalois L).2 hg,
    IntermediateField.fixingSubgroup_isOpen L, fun s hs => hL hs⟩
end GlobalTheory.CompanionTheory.RelSym
