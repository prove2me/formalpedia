-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.Hk_finv_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:22:08.65018+00:00
-- url     : https://prove2.me/submissions/88f605b8-d370-48de-9915-070a78ca028a

import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Definitions.hex_dd.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
section Lemmas
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
private theorem pb_actL_compContinuousLinearMap_eq_pb_mul {k : ℕ} (ω : Form (HS L N) k) (g e : Gp L N) (h : HS L N) :
    (pb g ω (actL e h)).compContinuousLinearMap (actL e) = pb (g * e) ω h := by
  unfold pb
  have hc : actL (g * e) = (actL g).comp (actL e) :=
    ContinuousLinearMap.ext fun x => actL_mul g e x
  rw [hc]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.comp_apply,
    Function.comp_def]
private theorem pb_mul_eq_pb_of_fInv_of_mem_Pos {k : ℕ} {ω : Form (HS L N) k} {a : Gp L N} (ha : FInv ω a) (g : Gp L N)
    {h : HS L N} (hh : h ∈ Pos L N) : pb (a * g) ω h = pb g ω h := by
  have hm : actL g h ∈ Pos L N := (g • (⟨h, hh⟩ : Pos L N)).2
  have h1 : pb a ω (actL g h) = ω (actL g h) := by
    unfold pb
    exact ha _ hm
  rw [← pb_actL_compContinuousLinearMap_eq_pb_mul, h1]
  unfold pb
  rfl
private theorem mn_compContinuousLinearMap_actL {k : ℕ} (S : Subgroup (Gm L N))
    (F : Quotient (QuotientGroup.rightRel S) → (HS L N [⋀^Fin k]→L[ℝ] ℝ)) (e : Gp L N) :
    (mn S F).compContinuousLinearMap (actL e) = mn S fun c => (F c).compContinuousLinearMap (actL e) := by
  unfold mn
  by_cases hfin : Finite (Quotient (QuotientGroup.rightRel S))
  · haveI := Fintype.ofFinite (Quotient (QuotientGroup.rightRel S))
    simp only [finsum_eq_sum_of_fintype]
    ext v
    simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  · have hinf : Infinite (Gm L N ⧸ S) := by
      rw [← not_finite_iff_infinite]
      intro hf
      exact hfin (Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm)
    have h0 : S.index = 0 := Subgroup.index_eq_zero_iff_infinite.2 hinf
    simp only [h0, Nat.cast_zero, _root_.inv_zero, zero_smul]
    ext v
    simp
end Lemmas
end PositivityTheory.KB.JoinReconstruction
end
end

set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution {k : ℕ} (q : GK L N) {ω : Form (HS L N) k} (hω : ∀ s, FInv ω (scal L N s))
    (s : InfinitePlace L → ℂˣ) : FInv (Hk q ω) (scal L N s) := by
  have hcomm : ∀ g : Gp L N, g * scal L N s = scal L N s * g := by
    intro g
    unfold scal
    funext w
    exact (GeneralLinearGroup.scalar_commute (s w) (g w)).symm
  unfold FInv Hk
  intro h hh
  rw [mn_compContinuousLinearMap_actL]
  simp only [pb_actL_compContinuousLinearMap_eq_pb_mul]
  unfold mn
  congr 1
  refine finsum_congr fun c => ?_
  show pb (toP L N (q * toK L N c.out) * scal L N s) ω h = pb (toP L N (q * toK L N c.out)) ω h
  rw [hcomm, pb_mul_eq_pb_of_fInv_of_mem_Pos (hω s) _ hh]
end PositivityTheory.KB.JoinReconstruction
