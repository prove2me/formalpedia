-- Prove2me | solution 1 for GlobalTheory.PstCoeff.isDR_resQ_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:15:48.436491+00:00
-- url     : https://prove2.me/submissions/49839fb6-e81c-4e30-9da3-a711915d0a19

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSstResToOfIsPst
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Theorems.hex_4f.hex_75.Thm_GlobalTheory_PstCoeff_DdR_resQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.PstCoeff
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K : FinExt l}
  {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
  (ρ : Representation LL ↥(GK K) V)
namespace GlobalTheory.PstCoeff
theorem _root_.solution [FiniteDimensional ℚ_[l] LL] : IsDR (P.PD K) (resQ ρ) ↔ IsDR (P.PD K) ρ := by
  have e : finrank ℚ_[l] ↥(DdR (P.PD K) (resQ ρ)) = finrank ℚ_[l] LL * finrank LL ↥(DdR (P.PD K) ρ) := by
    rw [DdR_resQ, finrank_mul_finrank]
    rfl
  rw [IsDR, IsDR, e, ← finrank_mul_finrank ℚ_[l] LL V, mul_left_comm]
  exact Nat.mul_right_inj finrank_pos.ne'
end GlobalTheory.PstCoeff
