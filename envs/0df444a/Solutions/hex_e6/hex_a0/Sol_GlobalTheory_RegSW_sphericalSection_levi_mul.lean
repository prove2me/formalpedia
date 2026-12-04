-- Prove2me | solution 1 for GlobalTheory.RegSW.sphericalSection_levi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:31:39.350075+00:00
-- url     : https://prove2.me/submissions/55149e6e-74dd-4783-a940-9dbfb1b93adc

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_30.hex_4b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalZero
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Theorems.hex_8b.hex_f6.Thm_GlobalTheory_RegSW_onX_levi
import Theorems.hex_92.hex_2f.Thm_GlobalTheory_RegSW_HasIw_isIwasawa
import Theorems.hex_8a.hex_47.Thm_GlobalTheory_Doubling_IsIwasawa_iwAbs_mul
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
open scoped NNReal
open MeasureTheory Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSW
variable {D : D7}
variable {T T₀ : HSp D} {r : ℕ} (d : HypDec T T₀ r)
variable (b : GL (Fin T.rank) (AE D))
namespace GlobalTheory.RegSW
theorem _root_.solution {d : HypDec T T₀ r} {b : GL (Fin T.rank) (AE D)} (h : HasIw d (Kmax T b)) (s : ℂ)
    (α : GL (Fin r) (AE D)) {k : GA D T} (hk : k ∈ Kmax T b) :
    sphericalSection d b s (d.levi α * k) = npow (absA D (Matrix.GeneralLinearGroup.det α)) (s + rhoH T r) := by
  have := h.isIwasawa.iwAbs_mul ⟨_, levi_mem d α⟩ hk
  rw [absDet, MonoidHom.comp_apply, MonoidHom.comp_apply, onX_levi] at this
  exact congrArg (npow · _) this
end GlobalTheory.RegSW
