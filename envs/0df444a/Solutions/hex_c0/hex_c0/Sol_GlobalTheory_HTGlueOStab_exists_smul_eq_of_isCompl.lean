-- Prove2me | solution 1 for GlobalTheory.HTGlueOStab.exists_smul_eq_of_isCompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:22:15.673985+00:00
-- url     : https://prove2.me/submissions/66ff451b-0ebe-489e-97ed-67be1a951590

import Mathlib
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_6c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphOrderStableOfDirections
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_31.hex_8a.Thm_GlobalTheory_ConeSq_smul_mem
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_60.hex_0c.Thm_GlobalTheory_LogDR_Chart_HasImage_sub_mem
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
open GlobalTheory GlobalTheory.HTGlueOStab
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]
namespace GlobalTheory.HTGlueOStab
theorem _root_.solution {C X : Type*} [CommRing C] [AddCommGroup X] [Module C X] {E M : Submodule C X}
    (hEM : IsCompl E M) (ε : C) {w e₃ : X} (h1 : ε • w = e₃) (he₃ : e₃ ∈ E) : ∃ a ∈ E, ε • a = e₃ := by
  have hw : w ∈ E ⊔ M := by rw [hEM.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, m, hm, rfl⟩ := Submodule.mem_sup.1 hw
  have h4 : ε • m = e₃ - ε • a := by rw [← h1, smul_add]; abel
  have hmE : ε • m ∈ E := h4 ▸ E.sub_mem he₃ (E.smul_mem ε ha)
  have h2 : ε • m = 0 := (Submodule.disjoint_def.1 hEM.disjoint) _ hmE (M.smul_mem ε hm)
  exact ⟨a, ha, by rw [← h1, smul_add, h2, add_zero]⟩
end GlobalTheory.HTGlueOStab
