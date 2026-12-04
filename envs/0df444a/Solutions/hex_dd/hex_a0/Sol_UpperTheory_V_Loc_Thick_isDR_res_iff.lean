-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.isDR_res_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:13:36.607408+00:00
-- url     : https://prove2.me/submissions/a21e5518-d965-4196-822c-f9d01984b2db

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
import Theorems.hex_72.hex_7a.Thm_GlobalTheory_BKRightExact_DdR_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module UpperTheory.V.Loc
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {l : ℕ} [Fact l.Prime]
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (L : Type) [Field L] [Algebra Qp L] [Algebra L LL] [Module L V] [IsScalarTower L LL V]
    [IsScalarTower Qp L V] (ρ : Representation LL G V) [FiniteDimensional L LL]
open GlobalTheory.BKRightExact
namespace UpperTheory.V.Loc.Thick
theorem _root_.solution : IsDR PD (res L ρ) ↔ IsDR PD ρ := by
  unfold IsDR
  rw [DdR_res]
  change finrank L ↥(DdR PD ρ) = _ ↔ _
  rw [← Module.finrank_mul_finrank L LL ↥(DdR PD ρ), ← Module.finrank_mul_finrank L LL V, mul_left_comm]
  exact Nat.mul_right_inj Module.finrank_pos.ne'
end UpperTheory.V.Loc.Thick
