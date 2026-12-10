-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SkewMod.skewPart_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T10:51:32.845268+00:00
-- url     : https://prove2.me/submissions/e610d3e2-6919-4b4f-8ac9-3d9f799614f2

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_76.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRadNMulLevM
import Definitions.hex_8b.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureConjugation
import Definitions.hex_7a.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarSkewMatricesConjScaling
import Theorems.hex_7a.hex_ff.Thm_GlobalTheory_MixModel_half_smul_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.CompanionTheory.QKAvg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SkewMod
open GlobalTheory.CompanionTheory.IwaAd GlobalTheory.CompanionTheory.CgMod
variable {D : D7} {n : ℕ}
namespace GlobalTheory.CompanionTheory.SkewMod
theorem _root_.solution {s : Mx D n n} (hs : s ∈ skewA D n) : skewPart D n s = s := by
  rw [skewPart, mem_skewA.1 hs, sub_neg_eq_add, smul_add]
  exact half_smul_add s
end GlobalTheory.CompanionTheory.SkewMod
