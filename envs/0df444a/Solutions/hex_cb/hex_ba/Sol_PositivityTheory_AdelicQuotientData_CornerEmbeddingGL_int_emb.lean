-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.int_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:02:21.946216+00:00
-- url     : https://prove2.me/submissions/0d693523-73af-46d1-9802-867242b8077e

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_8a.hex_e5.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CornerEmbeddingGL
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {k m : ℕ}
  {ι : GL (Fin k) F →* GL (Fin m) F}
namespace PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
theorem _root_.solution (hι : IsEmb ι) (κ : GL (Fin k) F) (hκ : κ ∈ GLnLocal.integralGL F k) :
    ι κ ∈ GLnLocal.integralGL F m := by
  rw [GLnLocal.mem_integralGL_iff] at hκ ⊢
  obtain ⟨h1, h2⟩ := hκ
  refine ⟨fun i c => ?_, fun i c => ?_⟩
  · change (ι κ).val i c ∈ _
    rw [hι, embM_apply]
    split_ifs
    · exact h1 _ _
    · rw [Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  · rw [← map_inv]
    change (ι κ⁻¹).val i c ∈ _
    rw [hι, embM_apply]
    split_ifs
    · exact h2 _ _
    · rw [Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
end PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
