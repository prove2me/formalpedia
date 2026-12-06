-- Prove2me | solution 1 for GlobalTheory.LKRes.ResSplit.comp_mem_intR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:48:05.391567+00:00
-- url     : https://prove2.me/submissions/bed27d11-cff2-4a13-ab2c-ccdeec287302

import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
import Definitions.hex_ef.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionBasisStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSumFrobeniusGcdStatement
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientsBoundedRootsUnityStatement
import Definitions.hex_47.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusAutomorphismGcdStatement
import Definitions.hex_a9.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionProductDecomposition
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_LKRes_ResSplit_mem_intR_iff
import Theorems.hex_52.hex_35.Thm_GlobalTheory_LKRes_ResSplit_comp_inclK
import Theorems.hex_df.hex_57.Thm_GlobalTheory_LKRes_ResSplit_comp_inclQ
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_7a.hex_04.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_norm_GK
import Theorems.hex_71.hex_c8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_Obar_iff
import Theorems.hex_8c.hex_d9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_GK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
namespace GlobalTheory.LKRes.ResSplit
theorem _root_.solution (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) {f : ℕ}
    (hq : qK p K = p ^ f) (r i : ℕ) (x : KQ p K r) (hx : x ∈ intKQ p K r) :
    comp p K hq r i x ∈ GlobalTheory.LKLoc.intR p K (r / Nat.gcd f r) := by
  have h : intKQ p K r ≤ (GlobalTheory.LKLoc.intR p K (r / Nat.gcd f r)).comap (comp p K hq r i).toRingHom := by
    apply Subring.closure_le.2
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · show comp p K hq r i (inclK p K r (a : K)) ∈ GlobalTheory.LKLoc.intR p K (r / Nat.gcd f r)
      rw [mem_intR_iff p K (r / Nat.gcd f r), comp_inclK]
      exact mem_Obar_iff.1 a.2
    · show comp p K hq r i (inclQ p K r (b : Qr p r)) ∈ GlobalTheory.LKLoc.intR p K (r / Nat.gcd f r)
      rw [mem_intR_iff p K (r / Nat.gcd f r), comp_inclQ, norm_GK]
      exact mem_Obar_iff.1 b.2
  exact h hx
end GlobalTheory.LKRes.ResSplit
