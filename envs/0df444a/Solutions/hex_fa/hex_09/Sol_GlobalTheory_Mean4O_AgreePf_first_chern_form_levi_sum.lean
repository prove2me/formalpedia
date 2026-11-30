-- Prove2me | solution 1 for GlobalTheory.Mean4O.AgreePf.first_chern_form_levi_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:27:08.08136+00:00
-- url     : https://prove2.me/submissions/504e8065-92b0-4e4d-a579-58a2f0de2647

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_5d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinearStatement
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimateStatement
import Definitions.hex_de.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormulaStatement
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreementOfPolynomialFamilies
import Theorems.hex_a0.hex_cf.Thm_GlobalTheory_Mean4O_AgreePf_cdAt_pot
import Theorems.hex_2c.hex_c2.Thm_GlobalTheory_Mean4O_AgreePf_cdAt_fun
import Theorems.hex_76.hex_5a.Thm_GlobalTheory_Mean4O_AgreePf_CdAt_add
import Theorems.hex_c7.hex_a7.Thm_GlobalTheory_Mean4O_AgreePf_leviAt_add
import Theorems.hex_f1.hex_8e.Thm_GlobalTheory_Mean4O_AgreePf_leviAt_add_rsmul
import Theorems.hex_0b.hex_ff.Thm_GlobalTheory_Mean4O_AgreePf_leviAt_rsmul
import Theorems.hex_08.hex_df.Thm_GlobalTheory_ShellMass_leviAt_add
import Theorems.hex_c6.hex_9e.Thm_GlobalTheory_ShellMass_leviAt_rsmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.AgreePf
namespace GlobalTheory.Mean4O.AgreePf
theorem _root_.solution {D : D7} {Y : ShimX D.what₂.Tau} (T : Real0 Y) (B : ℝ) (c : Y.Comp) (u : Wt Y) (s : ℝ)
    (g : (T.M c).Fun) (hg : (T.M c).Smooth g) (σ : Fin ((T.M c).n + 1)) :
    LeviEq ((T.M c).A σ) ((T.K B c).c1 (T.L B c u + s • T.a B c + (T.K B c).ar g) σ) ((T.F c).form u s g σ) := by
  intro j y hy w
  have pot := fun v => cdAt_pot ((T.K B c).firstChern_isPotential v σ) j hy
  have ht := cdAt_pot (T.th_pot c u σ) j hy
  have ha := cdAt_pot (T.a_pot c σ) j hy
  rw [(T.K B c).isOneCochain_add _ _ σ j y hy w, leviAt_add (pot _) (pot _), (T.K B c).isOneCochain_add _ _ σ j y hy w,
    leviAt_add (pot _) (pot _), (T.K B c).firstChern_smul_leviEq _ _ σ j y hy w, leviAt_rsmul _ (pot _),
    (T.K B c).c1_ar g hg σ j y hy w, T.c1_L B c u σ j y hy w, T.firstChern_leviEq_constant B c σ j y hy w]
  unfold An.form
  rw [leviAt_add (ht.add (ha.rsmul s)) (cdAt_fun (hg σ) j hy), leviAt_add_rsmul s ht ha]
end GlobalTheory.Mean4O.AgreePf
