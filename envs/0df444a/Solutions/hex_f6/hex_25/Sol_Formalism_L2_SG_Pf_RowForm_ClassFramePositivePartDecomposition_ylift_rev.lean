-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition.ylift_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:01:04.701712+00:00
-- url     : https://prove2.me/submissions/93d71a51-d1c3-47ca-af90-29e135e878f5

import Mathlib
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_e6.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_SecondNormalTransport
import Theorems.hex_cc.hex_bb.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_XspLeXplusQ
import Theorems.hex_9c.hex_33.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_hTCommQ
import Theorems.hex_47.hex_ed.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_memOrthQ
import Theorems.hex_95.hex_a9.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_memThPairsQ
import Theorems.hex_2b.hex_6a.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_orthAntiQ
import Theorems.hex_dd.hex_2b.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_orthOrthQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r : ℕ} {T T' : E} {F : LFlag S r T} {F' F'' : LFlag S r T'}
  {β : S.V ≃ₗ[E] S.V}
namespace Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
theorem _root_.solution (hTh : Th Λ F F' F'' β = Hp Λ F F') {y : S.V} (hy : y ∈ Ylift Λ F F'') : y ∈ UUE Λ F F' := by
  rw [← PI.UnitaryGroupMassFormula.ScalEquivGen.orthOrthQ (UUE Λ F F'), PI.UnitaryGroupMassFormula.ScalEquivGen.memOrthQ]
  intro h hh
  change h ∈ Hp Λ F F' at hh
  rw [← hTh] at hh
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hh
  rw [PI.UnitaryGroupMassFormula.ScalEquivGen.memThPairsQ] at hp
  have hp2 : p.2 ∈ orth S (UUE Λ F F'') := hp.1.1.2
  have hy1 : y ∈ UUE Λ F F'' := hy.1
  have hy2 : y ∈ orth S (Xplus F) := hy.2
  have e1 : S.hT p.2 y = 0 :=
    PI.UnitaryGroupMassFormula.ScalEquivGen.hTCommQ.mp ((PI.UnitaryGroupMassFormula.ScalEquivGen.memOrthQ.mp hp2) y hy1)
  have e2 : S.hT (p.1 - p.2) y = 0 :=
    PI.UnitaryGroupMassFormula.ScalEquivGen.memOrthQ.mp (PI.UnitaryGroupMassFormula.ScalEquivGen.orthAntiQ (PI.UnitaryGroupMassFormula.ScalEquivGen.XspLeXplusQ F) hy2) _ hp.1.2
  show S.hT p.1 y = 0
  have e : p.1 = (p.1 - p.2) + p.2 := by abel
  rw [e, map_add, LinearMap.add_apply, e1, e2, add_zero]
end Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
