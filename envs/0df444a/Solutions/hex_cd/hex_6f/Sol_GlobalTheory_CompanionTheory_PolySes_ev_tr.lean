-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PolySes.ev_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:33:53.697031+00:00
-- url     : https://prove2.me/submissions/85c3d5a2-c772-4537-90be-f86972cc991f

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Theorems.hex_02.hex_d3.Thm_GlobalTheory_CompanionTheory_PolySes_tr_single
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
namespace GlobalTheory.CompanionTheory.PolySes
theorem _root_.solution (Q : Poly Φ) {T T' : C} (φ : T ⟶ T') (ψ : Q.P T ⟶ Q.P T') (t : Φ.A.obj T')
    (hj : Q.j T ≫ ψ = φ ≫ Q.j T') (ht : t ∈ Φ.J.S T')
    (hX : (Φ.A.map ψ).hom (Q.X T) = Q.X T' + (Φ.A.map (Q.j T')).hom t) (c : ℕ →₀ Φ.A.obj T) :
    (Φ.A.map ψ).hom (ev Q T c) = ev Q T' (tr φ t c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single n y =>
    have hy : (Φ.A.map ψ).hom ((Φ.A.map (Q.j T)).hom y) = (Φ.A.map (Q.j T')).hom ((Φ.A.map φ).hom y) := by
      rw [← Cut.mapA_comp, ← Cut.mapA_comp, hj]
    have hjt : (Φ.A.map (Q.j T')).hom t ∈ Φ.J.S (Q.P T') := Φ.J.map_mem _ ht
    rw [ev_single, map_mul, hy, Φ.dp_map ψ n (Q.X_mem T), hX, Φ.dp_add n (Q.X_mem T') hjt, tr_single, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ev_single, map_mul, Φ.dp_map (Q.j T') p.2 ht]
    ring
end GlobalTheory.CompanionTheory.PolySes
