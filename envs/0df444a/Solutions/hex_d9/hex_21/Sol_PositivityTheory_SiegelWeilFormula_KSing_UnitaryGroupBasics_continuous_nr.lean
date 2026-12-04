-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics.continuous_nr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:42:07.934895+00:00
-- url     : https://prove2.me/submissions/c5b3d55a-770c-455a-ae86-604719ef6db5

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Definitions.hex_8c.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DZTranspose
import Definitions.hex_f5.hex_d8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SingularHermitian_MatrixEqFrameConjugate
import Theorems.hex_85.hex_9c.Thm_P2M_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_continuous_herm__4c60825f4c76
import Theorems.hex_f2.hex_5f.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_nU_mul_neg
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KSing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
set_option linter.unusedSectionVars false
open PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics
variable {n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics
theorem _root_.solution (nr : (Fin n → Fin n → ℝ) → GR n) (hnr : ∀ x, mR (nr x) = nU (herm x)) : Continuous nr := by
  have hH : Continuous fun x : Fin n → Fin n → ℝ => nU (herm x) :=
    Continuous.matrix_fromBlocks continuous_const continuous_herm' continuous_const continuous_const
  have hHn : Continuous fun x : Fin n → Fin n → ℝ => nU (-herm x) :=
    Continuous.matrix_fromBlocks continuous_const continuous_herm'.neg continuous_const continuous_const
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · exact (hH.congr fun x => (hnr x).symm : Continuous fun x => mR (nr x))
  · refine hHn.congr fun x => ?_
    refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
    have e : ((nr x : GL (Fin n ⊕ Fin n) ℂ) : M2 n) = nU (herm x) := hnr x
    show ((nr x : GL (Fin n ⊕ Fin n) ℂ) : M2 n) * nU (-herm x) = 1
    rw [e]; exact nU_mul_neg _
end PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics
