-- Prove2me | solution 1 for GlobalTheory.RatTrace.act_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:59:29.939668+00:00
-- url     : https://prove2.me/submissions/c5a41f8c-cbfd-497f-b282-df7c410516a3

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_a7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPoincareSeriesThetaVacuumStatement
import Definitions.hex_bd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldPoincareSeriesLatticeFourierStatement
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteRationalPointsCompletedLattice
import Definitions.hex_90.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsometryVacuumScalarGaussSumIntegral
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_RatTrace_fin_smul_iota
import Theorems.hex_ae.hex_fb.Thm_GlobalTheory_RatTrace_piW_act
import Theorems.hex_02.hex_02.Thm_GlobalTheory_FinWeilO_real_smul_real
import Theorems.hex_2f.hex_1e.Thm_GlobalTheory_FockCompare_Chart_pi_iota
import Theorems.hex_c0.hex_ea.Thm_GlobalTheory_FockCompare_Chart_real_ext
import Theorems.hex_09.hex_8e.Thm_GlobalTheory_FockCompare_Chart_real_iota
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_18.hex_63.Thm_GlobalTheory_LatNhds_actO_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.RatAut
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatTrace
open GlobalTheory.SplitScalar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {g : GA D S} {h : GA D T} {a : Matrix (Fin S.rank) (Fin S.rank) D.host.E}
  {b : Matrix (Fin T.rank) (Fin T.rank) D.host.E} (hg : Formalism.L2.Theta.mt S g = a.map (incA D))
  (hh : Formalism.L2.Theta.mt T h⁻¹ = b.map (incA D))
include hg hh
namespace GlobalTheory.RatTrace
theorem _root_.solution (hσ : Chart θ σ) (v : RW T S) : actO S T g⁻¹ h⁻¹ (iotaW σ T S v) =
    iotaW σ T S (actR S T (fun τ => a.map (tauE D τ)) (fun τ => b.map (tauE D τ)) v) := by
  refine hσ.real_ext (V := T) (W := S) ?_ (hσ.real_iota T S _) ?_
  · have e : (iotaW σ T S v : WO S T) = realIdem D • iotaW σ T S v := by
      have := fin_smul_iota hσ v
      rwa [sub_smul, one_smul, sub_eq_zero] at this
    rw [e, actO_smul]
    exact real_smul_real _
  · rw [piW_act hg hh hσ.inf, hσ.pi_iota, hσ.pi_iota]
end GlobalTheory.RatTrace
