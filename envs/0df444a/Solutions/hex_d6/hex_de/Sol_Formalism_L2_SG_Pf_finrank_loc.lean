-- Prove2me | solution 1 for Formalism.L2.SG.Pf.finrank_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:59:37.169915+00:00
-- url     : https://prove2.me/submissions/e5dec60f-a672-4253-944a-bea290034f5f

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_61.hex_ff.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeWeylDS
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_74.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CdHaarScale
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_e5.hex_13.Thm_Formalism_MainNotions_S_Inh_obj_isHCParam_u
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_63.hex_93.Thm_ReciprocityTheory_ChartRestriction_DS_HW_weyl_dimension_formula_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (u : D.what₂.Word) (v : InfinitePlace X.B.I.F) :
    (Module.finrank ℂ (X.Vloc u v) : ℝ) =
      ((dimPiU D.R.k (fun i => ((D.hcW u (X.pl v)).u i : ℝ)) : ℕ) : ℝ) := by
  have hanti : StrictAnti (fun i => ((D.hcW u (X.pl v)).u i : ℝ)) :=
    (Formalism.MainNotions.S.Inh.obj_isHCParam_u D.R (D.hcW u (X.pl v))).1
  have h1 := ReciprocityTheory.ChartRestriction.DS.HW.weyl_dimension_formula_unitary D.R.k _ (X.Vloc u v) (X.piLoc u v) hanti (X.piLoc_type u v)
  have hne : {d | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (π : Matrix (Fin D.R.k) (Fin D.R.k) ℂ → (H →L[ℂ] H)),
        IsHCTypeU D.R.k (fun i => ((D.hcW u (X.pl v)).u i : ℝ)) π ∧ Module.finrank ℂ H = d}.Nonempty :=
    ⟨_, X.Vloc u v, inferInstance, inferInstance, X.piLoc u v, X.piLoc_type u v, rfl⟩
  obtain ⟨H, i1, i2, π, hπ, hd⟩ := Nat.sInf_mem hne
  unfold dimPiU
  rw [← hd, h1]
  exact (ReciprocityTheory.ChartRestriction.DS.HW.weyl_dimension_formula_unitary D.R.k _ H π hanti hπ).symm
end Formalism.L2.SG.Pf
