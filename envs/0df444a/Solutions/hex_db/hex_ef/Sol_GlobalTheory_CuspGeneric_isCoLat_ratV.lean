-- Prove2me | solution 1 for GlobalTheory.CuspGeneric.isCoLat_ratV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:16:28.793781+00:00
-- url     : https://prove2.me/submissions/e2c57e77-e13b-4cd9-9ef4-dbe6271c3c70

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_10.hex_95.Thm_GlobalTheory_AdeleCocompact_exists_compact_adele
import Theorems.hex_3a.hex_c1.Thm_GlobalTheory_AdeleDiscrete_exists_nhds_zero_principal_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspGeneric
variable (E : Type) [Field E] [NumberField E]
namespace GlobalTheory.CuspGeneric
theorem _root_.solution (ι : Type) [Finite ι] : IsCoLat (ratV E ι) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨U, hU, h0⟩ := GlobalTheory.AdeleDiscrete.exists_nhds_zero_principal_eq_zero E
    obtain ⟨V, hVU, hVo, hV0⟩ := mem_nhds_iff.1 hU
    refine discreteTopology_of_isOpen_singleton_zero ?_
    have hW : IsOpen (Set.pi Set.univ fun _ : ι => V) :=
      isOpen_set_pi Set.finite_univ fun _ _ => hVo
    convert hW.preimage (continuous_subtype_val (p := fun x => x ∈ ratV E ι)) using 1
    ext ⟨_, x, rfl⟩
    constructor
    · intro h p _
      have h1 := congrFun (congrArg Subtype.val (Set.mem_singleton_iff.1 h)) p
      exact h1.symm ▸ hV0
    · intro h
      have hx : x = 0 := funext fun p => h0 (x p) (hVU (h p trivial))
      subst hx
      exact Subtype.ext (map_zero _)
  · obtain ⟨K, hK, h⟩ := GlobalTheory.AdeleCocompact.exists_compact_adele E
    refine ⟨Set.pi Set.univ fun _ => K, isCompact_univ_pi fun _ => hK, fun x => ?_⟩
    choose y hy using fun p => h (x p)
    refine ⟨_, ⟨fun p => -y p, rfl⟩, fun p _ => ?_⟩
    change algebraMap E (Ad E) (-y p) + x p ∈ K
    rw [map_neg, neg_add_eq_sub]
    exact hy p
end GlobalTheory.CuspGeneric
