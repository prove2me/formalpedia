-- Prove2me | solution 1 for GlobalTheory.Published.SiegelSectionIwasawa.hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T18:42:49.187483+00:00
-- url     : https://prove2.me/submissions/6b3e882f-07d1-4398-bd43-be84a9fdfb7c

import Mathlib
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilize
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SphericalSectionOfMemCompact
import Definitions.hex_71.hex_d2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelSectionLeviMulEqAbsDetPow_457a9cbf5f122710
import Theorems.hex_72.hex_2a.Thm_GlobalTheory_Published_SiegelSectionIwasawa_exists_levels
import Theorems.hex_93.hex_cb.Thm_GlobalTheory_RegSW_Model_isAniso_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical ComplexOrder
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RegSch
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelSectionIwasawa
variable {D : D7}
namespace GlobalTheory.Published.SiegelSectionIwasawa
theorem _root_.solution (D : D7) : ∃ (V V₀ : HSp D) (r : ℕ) (d : HypDec V V₀ r) (l : Lvl V) (l₀ : Lvl V₀),
    IsAniso V₀ ∧ 0 < r ∧ l.Good ∧ l₀.Good ∧ Compat d l l₀ ∧ HasIw d l.K ∧ rhoH V r = 1 / 2 := by
  obtain ⟨l, l₀, h⟩ := exists_levels (GlobalTheory.RegSW.Model.hypTwo D)
  refine ⟨_, _, 1, _, l, l₀, GlobalTheory.RegSW.Model.isAniso_zero D, Nat.one_pos, h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  show ((2 : ℕ) - (1 : ℕ) : ℝ) / 2 = 1 / 2
  norm_num
end GlobalTheory.Published.SiegelSectionIwasawa
