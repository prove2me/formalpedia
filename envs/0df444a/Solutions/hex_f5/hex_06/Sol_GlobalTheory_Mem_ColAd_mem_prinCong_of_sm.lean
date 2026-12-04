-- Prove2me | solution 1 for GlobalTheory.Mem.ColAd.mem_prinCong_of_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:06:35.068863+00:00
-- url     : https://prove2.me/submissions/fed94469-06c2-4324-9abe-aef7bc876659

import Mathlib
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Theorems.hex_91.hex_f9.Thm_GlobalTheory_Mem_ColAd_Sm_mulVec
import Theorems.hex_cb.hex_a6.Thm_GlobalTheory_Mem_ColAd_ratM_mulVec
import Theorems.hex_04.hex_23.Thm_GlobalTheory_Mem_ColAd_dep_ne_zero
import Theorems.hex_20.hex_c9.Thm_GlobalTheory_Mem_ColAd_mem_stdAt_val
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_Mem_Col2_PtExist_mat_mulVec
import Theorems.hex_f7.hex_3f.Thm_GlobalTheory_Mem_Col2_PtExist_mat_symm_mul
import Theorems.hex_7d.hex_35.Thm_GlobalTheory_Mem_Col2_valued_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open GlobalTheory.Mem.Col2.PtExist (mat mat_mulVec mat_symm_mul)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ColAd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "ι" => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)
variable {P : HeightOneSpectrum (𝓞 E)}
variable [StarRing E]
namespace GlobalTheory.Mem.ColAd
theorem _root_.solution {c : ℕ} (k : GLint E n P) (h : Sm Valued.v (dep P c) (ratM P k.1 - 1)) : k ∈ prinCong n P c := by
  intro x hx
  refine mem_stdAt_val.2 fun i => ?_
  have h1 := h.mulVec (mem_stdAt_val.1 hx) i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ratM_mulVec, mul_one, Pi.sub_apply, ← map_sub, valued_algebraMap] at h1
  rw [valued_algebraMap, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
  exact (inv_mul_le_one₀ (zero_lt_iff.2 (dep_ne_zero c))).2 h1
end GlobalTheory.Mem.ColAd
