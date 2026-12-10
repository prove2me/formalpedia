-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw.rat_lag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T11:18:28.952763+00:00
-- url     : https://prove2.me/submissions/3fe404af-c219-473e-b8b0-f319f72c494c

import Mathlib
import Definitions.hex_4f.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SphericalSplitting_SphericalEisensteinGrowth
import Definitions.hex_a2.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabilizerImageNoDualComponent
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_ThK_Dbl_IsEmb_rat
import Theorems.hex_2a.hex_02.Thm_GlobalTheory_ThK_Dbl_Law_rat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW PositivityTheory.RegularEisensteinLemmas
open GlobalTheory.Core.Rk.SWLaw (zeroSp)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
variable {D : D7} {T T₀ T' : HSp D} {r : ℕ}
namespace GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
theorem _root_.solution {n a b : ℕ} (M : Matrix (Fin n) (Fin a) D.host.E) (N : Matrix (Fin n) (Fin b) D.host.E) :
    rat ((Matrix.fromCols M N).submatrix id finSumFinEquiv.symm) =
      (Matrix.fromCols (rat M) (rat N)).submatrix id finSumFinEquiv.symm := by
  funext i j
  change incA D (Matrix.fromCols M N i (finSumFinEquiv.symm j)) = Matrix.fromCols (rat M) (rat N) i (finSumFinEquiv.symm j)
  generalize finSumFinEquiv.symm j = s
  cases s <;> rfl
end GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
