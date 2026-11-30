-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_genIdx_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:58:02.07518+00:00
-- url     : https://prove2.me/submissions/bede6029-3d3c-4e70-a406-31395a3529a3

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_5f.hex_0f.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Comm_of_span
import Theorems.hex_1e.hex_cc.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_genIdx_via
import Theorems.hex_a6.hex_ec.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_del_pos
import Theorems.hex_ea.hex_c6.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_del_nested
import Theorems.hex_7a.hex_2b.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_span_map
import Theorems.hex_f9.hex_c5.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_Lat_inf
import Theorems.hex_ae.hex_94.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_idx_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {u : Fin e → S.V} (hu : LinearIndependent E u) {A B : Submodule (𝓞 E) (Fin e → E)}
    (hA : j_Lat A) (hB : j_Lat B) :
    genIdx S (A.map (j_iotaO u)) (B.map (j_iotaO u)) = (j_del B : ℝ) / (j_del A : ℝ) := by
  have hD := j_Lat_inf hA hB
  have sp : ∀ X : Submodule (𝓞 E) (Fin e → E), j_Lat X →
      spanE S (X.map (j_iotaO u)) = LinearMap.range (j_iota u) := by
    intro X hX
    rw [j_span_map, hX.2, Submodule.map_top]
  rw [g_genIdx_via (D := (A ⊓ B).map (j_iotaO u)) (hA.1.map _) (hB.1.map _)
    (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)
    (g_Comm_of_span (hA.1.map _) (by rw [sp A hA, sp _ hD]))
    (g_Comm_of_span (hB.1.map _) (by rw [sp B hB, sp _ hD])), j_idx_map hu, j_idx_map hu]
  have e1 := j_del_nested hA hD inf_le_left
  have e2 := j_del_nested hB hD inf_le_right
  have pA : (0 : ℝ) < (j_del A : ℝ) := by exact_mod_cast j_del_pos hA
  have pB : (0 : ℝ) < (j_del B : ℝ) := by exact_mod_cast j_del_pos hB
  have pD : (0 : ℝ) < (j_del (A ⊓ B) : ℝ) := by exact_mod_cast j_del_pos hD
  have e1' : (j_del (A ⊓ B) : ℝ) =
      (((A ⊓ B).toAddSubgroup.relIndex A.toAddSubgroup : ℕ) : ℝ) * (j_del A : ℝ) := by exact_mod_cast e1
  have e2' : (j_del (A ⊓ B) : ℝ) =
      (((A ⊓ B).toAddSubgroup.relIndex B.toAddSubgroup : ℕ) : ℝ) * (j_del B : ℝ) := by exact_mod_cast e2
  have r1 : (((A ⊓ B).toAddSubgroup.relIndex A.toAddSubgroup : ℕ) : ℝ) = (j_del (A ⊓ B) : ℝ) / (j_del A : ℝ) := by
    rw [e1']; field_simp
  have r2 : (((A ⊓ B).toAddSubgroup.relIndex B.toAddSubgroup : ℕ) : ℝ) = (j_del (A ⊓ B) : ℝ) / (j_del B : ℝ) := by
    rw [e2']; field_simp
  rw [r1, r2]
  field_simp
end Formalism.MainNotions.LatticeGluingRadicals
