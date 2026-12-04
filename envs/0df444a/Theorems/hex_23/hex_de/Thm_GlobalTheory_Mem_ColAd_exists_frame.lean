-- Prove2me | Theorems.hex_23.hex_de.Thm_GlobalTheory_Mem_ColAd_exists_frame
-- name    : GlobalTheory.Mem.ColAd.exists_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:49:57.391481+00:00
-- url     : https://prove2.me/theorems/23de211b-d8ac-5434-8f83-f95341a19881
-- title:
--   Col Ad: exists frame
-- statement:
--   The Col Ad construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemPrinCongOfSm.lean#L144-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemPrinCongOfSm.lean#L144-L210

import Mathlib
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_DescentPairing_exists_frame
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_Mem_Col2_PtExist_mat_mulVec
import Theorems.hex_f7.hex_3f.Thm_GlobalTheory_Mem_Col2_PtExist_mat_symm_mul
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_75.hex_07.Thm_GlobalTheory_VeryAmplePow_exists_frame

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

theorem GlobalTheory.Mem.ColAd.exists_frame (x : GL (Fin n) (AfE F E)) (P : HeightOneSpectrum (𝓞 E)) (c : ℕ) :
    ∃ f : Sp E n ≃ₗ[E] Sp E n, CharValCompare.IsFr P (Formalism.UG.CS.globLat x (stdLat E n)) f ∧
      Sm Valued.v (dep P c) (locM P x⁻¹ * ratM P f - 1) := by sorry
