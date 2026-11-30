-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lreg_RegXQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:59:19.178127+00:00
-- url     : https://prove2.me/submissions/e63e5a5d-f64e-4219-b715-10fcf66d2cf1

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_54.hex_fb.Thm_Formalism_MainNotions_LiftingTheory_liftb_neZero
import Theorems.hex_44.hex_a5.Thm_Formalism_MainNotions_LiftingTheory_liftb_letE_mem
import Theorems.hex_e3.hex_9f.Thm_Formalism_MainNotions_LiftingTheory_liftb_split
import Theorems.hex_91.hex_56.Thm_Formalism_MainNotions_LiftingTheory_lreg_ring
import Theorems.hex_60.hex_3a.Thm_Formalism_MainNotions_LiftingTheory_lreg_X
import Theorems.hex_63.hex_87.Thm_Formalism_MainNotions_LiftingTheory_lreg_Q
import Theorems.hex_4a.hex_4f.Thm_Formalism_MainNotions_LiftingTheory_lreg_mul_single
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (hreg : ∀ c : O, ((PD.p : ℕ) : O) * c = 0 → c = 0)
    (T : LocLat G Qp LL O) (hfree : Formalism.MainNotions.DeltaInvariantLattices.wachFree W T) : liftb_RegXQ W T := by
  have := liftb_neZero W
  obtain ⟨rX, hrX⟩ := lreg_X W (W.s - 1)
  obtain ⟨rQ, hrQ⟩ := lreg_Q W
  have hXi : ∀ i : ZMod n, W.X i = PowerSeries.X ^ (PD.p ^ (W.s - 1)) +
      ((PD.p : ℕ) : PowerSeries O) * rX i := by
    intro i
    show ((W.φA ^ (W.s - 1)) letπ) i = _
    rw [hrX]
    rfl
  have hQi : ∀ i : ZMod n, W.Q i = ((PD.p : ℕ) : PowerSeries O) + W.X i * rQ i := by
    intro i
    rw [hrQ]
    rfl
  intro x hx ⟨m, hm, hxm⟩
  have key : ∀ i : ZMod n, ∃ y ∈ W.N T, (letE i : LetA O n) • x = W.X • y := by
    intro i
    obtain ⟨r, b, hb, huniq⟩ := hfree.2 i
    obtain ⟨a, ha, _⟩ := huniq _ (liftb_letE_mem W T i hx)
    obtain ⟨c, hc, _⟩ := huniq _ (liftb_letE_mem W T i hm)
    have hmem : W.Q • ((letE i : LetA O n) • x) ∈ W.Nl T i :=
      (W.Nl T i).smul_mem _ (liftb_letE_mem W T i hx)
    have e1 : W.Q • ((letE i : LetA O n) • x) =
        ∑ j, (Pi.single i (W.Q i * a j) : LetA O n) • b j := by
      rw [ha, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [smul_smul, lreg_mul_single]
    have e2 : W.Q • ((letE i : LetA O n) • x) =
        ∑ j, (Pi.single i (W.X i * c j) : LetA O n) • b j := by
      rw [smul_comm, hxm, smul_comm, hc, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [smul_smul, lreg_mul_single]
    have heq : (fun j => W.Q i * a j) = fun j => W.X i * c j :=
      (huniq _ hmem).unique e1 e2
    have hdiv : ∀ j, ∃ a', a j = W.X i * a' := fun j =>
      lreg_ring PD.p hreg (W.X i) (W.Q i) (a j) (c j) (rX i) (rQ i) _ (hXi i) (hQi i)
        (congrFun heq j)
    choose a' ha' using hdiv
    refine ⟨∑ j, (Pi.single i (a' j) : LetA O n) • b j,
      Submodule.sum_mem _ (fun j _ => (W.N T).smul_mem _ (liftb_Nl_le W T i (hb j))), ?_⟩
    rw [ha, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_smul, lreg_mul_single, ← ha']
  choose y hy hyy using key
  refine ⟨∑ i, y i, Submodule.sum_mem _ (fun i _ => hy i), ?_⟩
  rw [Finset.smul_sum, ← Finset.sum_congr rfl (fun i _ => hyy i), ← liftb_split W T x]
end Formalism.MainNotions.LiftingTheory
