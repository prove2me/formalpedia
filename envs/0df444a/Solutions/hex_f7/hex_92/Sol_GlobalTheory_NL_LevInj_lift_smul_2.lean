-- Prove2me | solution 2 for GlobalTheory.NL.LevInj.lift_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:09:02.08468+00:00
-- url     : https://prove2.me/submissions/788c0966-ccc4-4451-8b77-4a611fb4843f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
import Theorems.hex_6b.hex_f0.Thm_P2M_GlobalTheory_NL_LevInj__V_inj_63e7383b2d2d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.LevInj
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace GlobalTheory.NL.LevInj
theorem _root_.solution (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL)
    (f : ↥(W.N T) → ℤ → T.V ⊗[Qp] B)
    (hf : ∀ x k, W.levN T i ζ x k = ιV PD (LL := LL) (V := T.V) (f x k)) (a : LetA O n) (x : ↥(W.N T)) :
    f (a • x) = conv (W.lev i ζ a) (f x) := by
  funext k
  apply ιV_inj (PD := PD) (LL := LL) (V := T.V)
  unfold conv
  rw [← hf, W.levN_smul]
  refine Eq.trans ?_ (AddMonoidHom.map_finsum_of_injective
    (ιV PD (LL := LL) (V := T.V)).toAddMonoidHom (ιV_inj (PD := PD) (LL := LL) (V := T.V)) _).symm
  refine finsum_congr fun j => ?_
  rw [hf]
  exact (map_smul _ _ _).symm
end GlobalTheory.NL.LevInj
