-- Prove2me | solution 1 for GlobalTheory.Mean4O.Cauchy.first_chern_form_levi_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:14:02.630527+00:00
-- url     : https://prove2.me/submissions/46eaef0e-0010-4138-bf87-dbde882c2c69

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimateStatement
import Definitions.hex_83.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormula
import Definitions.hex_92.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimate
import Theorems.hex_61.hex_72.Thm_GlobalTheory_Mean4O_Cauchy_loc_pot
import Theorems.hex_5e.hex_49.Thm_GlobalTheory_Mean4O_Cauchy_loc_fun
import Theorems.hex_14.hex_20.Thm_GlobalTheory_Mean4O_Cauchy_loc_add
import Theorems.hex_5f.hex_3c.Thm_GlobalTheory_Mean4O_Cauchy_loc_rsmul
import Theorems.hex_14.hex_69.Thm_GlobalTheory_Mean4O_Cauchy_leviAt_add
import Theorems.hex_1f.hex_46.Thm_GlobalTheory_Mean4O_Cauchy_leviAt_rsmul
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
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Cauchy
namespace GlobalTheory.Mean4O.Cauchy
theorem _root_.solution {e : ℕ} {M : Man e} (K : Calc M) (v a : K.V) (s : ℝ) (g : M.Fun) (hg : M.Smooth g) (σ : Fin (M.n + 1))
    {P Q : LocPot (M.X σ)} (hP : IsPotential (M.A σ) P) (hQ : IsPotential (M.A σ) Q)
    (hv : LeviEq (M.A σ) (K.c1 v σ) P) (ha : LeviEq (M.A σ) (K.c1 a σ) Q) :
    LeviEq (M.A σ) (K.c1 (v + s • a + K.ar g) σ) (P + Q.rsmul s + LocPot.ofFun (g σ)) := by
  intro j y hy w
  have l := fun x => loc_pot (K.firstChern_isPotential x σ)
  rw [K.isOneCochain_add _ _ σ j y hy w, leviAt_add (l _) (l _) j hy, K.isOneCochain_add _ _ σ j y hy w, leviAt_add (l _) (l _) j hy,
    K.firstChern_smul_leviEq _ _ σ j y hy w, leviAt_rsmul _ (l _) j hy, K.c1_ar g hg σ j y hy w, hv j y hy w, ha j y hy w,
    leviAt_add (loc_add (loc_pot hP) (loc_rsmul _ (loc_pot hQ))) (loc_fun (hg σ)) j hy,
    leviAt_add (loc_pot hP) (loc_rsmul _ (loc_pot hQ)) j hy, leviAt_rsmul _ (loc_pot hQ) j hy]
end GlobalTheory.Mean4O.Cauchy
