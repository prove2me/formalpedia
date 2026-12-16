-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdLift.exists_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:30:44.601086+00:00
-- url     : https://prove2.me/submissions/0dae2d10-054d-42fe-b6c8-d00112df4e56

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_f6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcPrVEqOneOfAdAt
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
import Definitions.hex_2d.hex_09.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitA
import Definitions.hex_2e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryAdelicSupportedAtBadPrimePlace
import Theorems.hex_b7.hex_8d.Thm_GlobalTheory_Mem_Col2_AdLift_map_dev_self
import Theorems.hex_96.hex_1a.Thm_GlobalTheory_Mem_Col2_AdLift_map_dev_ne
import Theorems.hex_46.hex_63.Thm_GlobalTheory_Mem_Col2_AdLift_mat_ext
import Theorems.hex_88.hex_dc.Thm_GlobalTheory_Mem_Col2_AdLift_map_cT_dev
import Theorems.hex_a9.hex_4a.Thm_GlobalTheory_Mem_Col2_AdLift_cT_cT
import Theorems.hex_10.hex_6a.Thm_Formalism_L2_DIV_cT_cT
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_05.hex_41.Thm_GlobalTheory_CharValCompare_conjP_conjP
import Theorems.hex_cf.hex_e0.Thm_GlobalTheory_Mem_Col2_PtExist_mem_uad_iff
import Theorems.hex_28.hex_7a.Thm_GlobalTheory_UnitarySplit_mat_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdLift
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F}
variable [StarRing E] (hc : CMData F E)
local notation "σ" => Formalism.UG.sigR (CMData.sig hc) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.Mem.Col2.AdLift
theorem _root_.solution {n : ℕ} {P : HeightOneSpectrum (𝓞 E)} (hP : conjPrime₂ P ≠ P) (A : GL (Fin n) (P.adicCompletion E)) :
    ∃ z ∈ UAd hc n, (∀ w, w ≠ P → w ≠ conjPrime₂ P → ∀ i j, adAt F w (z.1 i j) = if i = j then 1 else 0) ∧
      ∀ i j, adAt F P (z.1 i j) = A.1 i j := by
  set g := 1 + dev F P A.1 with hg
  set g' := 1 + dev F P (A⁻¹).1 with hg'
  have h1 : g' * g = 1 := mat_ext fun w => by
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    by_cases e : w = P
    · subst e
      rw [map_dev_self, map_dev_self, Units.inv_mul]
    · rw [map_dev_ne F e, map_dev_ne F e, mul_one]
  have h2 : cT σ g * cT σ g' = 1 := by rw [← _root_.Formalism.UG.cT_mul, h1, _root_.Formalism.UG.cT_one]
  have h3 : cT σ g * g = g * cT σ g := mat_ext fun w => by
    rw [Matrix.map_mul, Matrix.map_mul]
    by_cases e : w = P
    · subst e
      rw [map_cT_dev hc hP, mul_one, one_mul]
    · rw [map_dev_ne F e, mul_one, one_mul]
  have h4 : cT σ (g * cT σ g') * (g * cT σ g') = 1 := by
    rw [_root_.Formalism.UG.cT_mul, cT_cT, mul_assoc, ← mul_assoc (cT σ g), h3, mul_assoc, h2, mul_one, h1]
  refine ⟨⟨g * cT σ g', cT σ (g * cT σ g'), mul_eq_one_comm.1 h4, h4⟩, (PtExist.mem_uad_iff _).2 h4,
    fun w hw hw' i j => ?_, fun i j => ?_⟩
  · have e : (g * cT σ g').map (adAt F w) = 1 := by
      rw [Matrix.map_mul, map_dev_ne F hw, map_cT_dev hc (fun e => hw' (by rw [← e, CharValCompare.conjP_conjP])), mul_one]
    have := congrFun (congrFun e i) j
    rw [Matrix.map_apply, Matrix.one_apply] at this
    exact this
  · have e : (g * cT σ g').map (adAt F P) = A.1 := by
      rw [Matrix.map_mul, map_dev_self, map_cT_dev hc hP, mul_one]
    exact congrFun (congrFun e i) j
end GlobalTheory.Mem.Col2.AdLift
