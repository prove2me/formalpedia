-- Prove2me | solution 1 for GlobalTheory.FlagChange.fvec_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:28:34.369384+00:00
-- url     : https://prove2.me/submissions/bbd2c769-2897-4bf2-8350-e35999ba17f2

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_cd.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupMUIndep
import Definitions.hex_50.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeRationalFlagIffRationalUnipot
import Theorems.hex_14.hex_2a.Thm_GlobalTheory_FlagChange_isotropicSpan_orthogonal_anisotropicVector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlagChange
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace GlobalTheory.FlagChange
theorem _root_.solution (F : FlagG S r T) (hT : T ≠ 0) : LinearIndependent E F.fvec := by
  unfold FlagG.fvec
  refine linearIndependent_fin_snoc.2 ⟨F.e_indep, fun hz => ?_⟩
  have h := isotropicSpan_orthogonal_anisotropicVector F (x := F.z) hz
  rw [F.z_norm] at h
  exact hT (neg_eq_zero.1 h)
end GlobalTheory.FlagChange
