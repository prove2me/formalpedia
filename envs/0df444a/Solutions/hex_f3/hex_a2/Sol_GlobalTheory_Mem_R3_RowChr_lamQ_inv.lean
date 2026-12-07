-- Prove2me | solution 1 for GlobalTheory.Mem.R3.RowChr.lamQ_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:10:53.505112+00:00
-- url     : https://prove2.me/submissions/7cae4fba-12de-467e-a89e-442d370ac3d3

import Mathlib
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori
import Definitions.hex_df.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTupleUnitaryFormsEquivPeriodRowForms
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_01.hex_fe.Def_Formalism_LocalToGlobal_Columns_DetChrOf
import Definitions.hex_4d.hex_11.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IdTransSM
import Definitions.hex_eb.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLevelCharacterTranslationEqFlagCharacter
import Theorems.hex_ab.hex_63.Thm_GlobalTheory_Mem_R3_RowChr_coarseBlockIndex_eq_twoBlock
import Theorems.hex_a8.hex_e0.Thm_GlobalTheory_Mem_R3_RowChr_blockDeterminant_eq_diagonalBlockDet
import Theorems.hex_2b.hex_63.Thm_GlobalTheory_Mem_R3_RowChr_reindex_refl
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_da.hex_8f.Thm_Formalism_L2_Col_lamQ_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowChr
variable {κ K : Type} [CommRing κ] [Field K]
namespace GlobalTheory.Mem.R3.RowChr
theorem _root_.solution {a n r b : ℕ} (e : a = n) (hn : n = r + b) (ξ : κˣ →* Kˣ)
    (R : GL (Fin a) κ) (u : GL (Fin n) κ)
    (hu : u = (Units.map (Matrix.reindexAlgEquiv κ κ (finCongr e)).toMonoidHom R)⁻¹ * 1)
    (hm : u ∈ Formalism.L2.Col.HQ κ n r b) :
    (Formalism.L2.Col.lamQ ξ n r b)⁻¹⁻¹ ⟨u, hm⟩ = (ξ (dBlk (blk2 r) 1 R))⁻¹ := by
  subst e
  rw [reindex_refl, mul_one] at hu
  have hR : R ∈ Formalism.L2.Col.HQ κ a r b := by
    have : R = u⁻¹ := by rw [hu, inv_inv]
    rw [this]
    exact inv_mem hm
  have e1 : (⟨u, hm⟩ : Formalism.L2.Col.HQ κ a r b) = (⟨R, hR⟩ : Formalism.L2.Col.HQ κ a r b)⁻¹ := Subtype.ext hu
  rw [inv_inv, e1, map_inv, Formalism.L2.Col.lamQ_apply, blockDeterminant_eq_diagonalBlockDet (coarseBlockIndex_eq_twoBlock hn)]
end GlobalTheory.Mem.R3.RowChr
