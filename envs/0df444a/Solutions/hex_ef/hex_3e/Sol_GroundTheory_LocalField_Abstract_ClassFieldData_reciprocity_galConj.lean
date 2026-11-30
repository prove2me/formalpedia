-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.reciprocity_galConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:26:58.913915+00:00
-- url     : https://prove2.me/submissions/f5f18e0f-cb8e-4b95-966a-afeec9d273c9

import Mathlib
import Definitions.hex_c9.hex_fc.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityMap
import Definitions.hex_d3.hex_d4.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormFormula
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Theorems.hex_72.hex_f1.Thm_GroundTheory_LocalField_Abstract_tateZeroConj_mk
import Theorems.hex_f2.hex_f4.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_valuation_conj
import Theorems.hex_f5.hex_6f.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_FrobeniusLift_coe_field_conj
import Theorems.hex_71.hex_81.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_exists_frobeniusLift_mk
import Theorems.hex_17.hex_45.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_mk_eq_norm
import Theorems.hex_61.hex_6a.Thm_GroundTheory_LocalField_Abstract_coe_norm_congr
import Theorems.hex_76.hex_bb.Thm_GroundTheory_LocalField_Abstract_smul_mem_fixedModule


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
open ProfiniteInteger
open GroundTheory.LocalField.Abstract.ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A : Type*} [CommGroup A] [MulDistribMulAction G A] {D : ClassFieldData G A}
variable [TotallyDisconnectedSpace G]
namespace GroundTheory.LocalField.Abstract.ClassFieldData
theorem _root_.solution (hax : ClassFieldAxiom G A) [IsDiscreteModule G A] (σ : G)
    {K L : OpenSubgroup G} (hLK : L ≤ K) [((L : Subgroup G).subgroupOf K).Normal]
    (q : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) :
    D.reciprocity (conjOpen_mono σ hLK) hax (galConj σ K L q) =
      tateZeroConj σ K L (D.reciprocity hLK hax q) := by
  obtain ⟨s, rfl⟩ := exists_frobeniusLift_mk (D := D) hLK q
  set t := s.conj σ with htdef
  have hfield := s.coe_field_conj σ hLK
  obtain ⟨π, hπ⟩ := D.exists_prime (s.field L hLK)
  let π' : fixedModule A (((t.field (conjOpen σ L) (conjOpen_mono σ hLK)) : OpenSubgroup G) :
      Subgroup G) := ⟨σ • (π : A), hfield ▸ smul_mem_fixedModule π.2 σ⟩
  have hπ' : D.valuation (t.field (conjOpen σ L) (conjOpen_mono σ hLK)) π' = Multiplicative.ofAdd 1 := by
    rw [valuation_conj σ hfield π π' rfl, hπ]
  have e1 : galConj σ K L ((⟨s.elt, s.mem⟩ : (K : Subgroup G)) :
      (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) =
      ((⟨t.elt, t.mem⟩ : ((conjOpen σ K : OpenSubgroup G) : Subgroup G)) : _ ⧸ _) := rfl
  rw [e1, D.reciprocity_mk_eq_norm (conjOpen_mono σ hLK) hax t hπ',
    D.reciprocity_mk_eq_norm hLK hax s hπ, tateZeroConj_mk]
  congr 1
  apply Subtype.ext
  show _ = σ • (norm A (K : Subgroup G) ((s.field L hLK : OpenSubgroup G) : Subgroup G) π : A)
  rw [smul_norm_conjOpen σ K (s.field L hLK) π]
  have : ((((s.field L hLK : OpenSubgroup G) : Subgroup G).map (MulAut.conj σ).toMonoidHom).subgroupOf
      ((conjOpen σ K : OpenSubgroup G) : Subgroup G)).FiniteIndex := by
    rw [← hfield]
    infer_instance
  exact coe_norm_congr rfl hfield _
end GroundTheory.LocalField.Abstract.ClassFieldData
