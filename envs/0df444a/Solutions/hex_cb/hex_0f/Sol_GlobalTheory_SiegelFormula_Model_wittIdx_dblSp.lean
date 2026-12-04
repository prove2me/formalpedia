-- Prove2me | solution 1 for GlobalTheory.SiegelFormula.Model.wittIdx_dblSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:19:58.703073+00:00
-- url     : https://prove2.me/submissions/80ae89f7-f130-430b-96c7-12c71f4ffb55

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Theorems.hex_54.hex_cd.Thm_GlobalTheory_SiegelFormula_Model_bddAbove_witt
import Theorems.hex_7c.hex_3c.Thm_GlobalTheory_SiegelFormula_Model_two_mul_wittIdx_le
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0d.hex_42.Thm_GlobalTheory_Eis_Conv_Bdd_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct ENNReal Matrix Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelFormula GlobalTheory.SiegelFormula.Model
variable {D : D7}
namespace GlobalTheory.SiegelFormula.Model
theorem _root_.solution (V : HSp D) : Formalism.MainNotions.SchurIrreducible.wittIdx (dblSp V) = V.rank := by
  have h1 : 2 * Formalism.MainNotions.SchurIrreducible.wittIdx (dblSp V) ≤ V.rank + V.rank := two_mul_wittIdx_le (dblSp V)
  let f : V.V →ₗ[D.host.E] (dblSp V).V := LinearMap.prod LinearMap.id LinearMap.id
  have hf : Function.Injective f := fun x y h => congrArg Prod.fst h
  have h2 : V.rank ≤ Formalism.MainNotions.SchurIrreducible.wittIdx (dblSp V) := le_csSup (bddAbove_witt _)
    ⟨LinearMap.range f, (LinearMap.finrank_range_of_inj hf).trans V.rank_eq, by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      change V.hT x y + -V.hT x y = 0
      exact add_neg_cancel _⟩
  omega
end GlobalTheory.SiegelFormula.Model
