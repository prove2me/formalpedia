-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrForm.wz_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:32:40.365451+00:00
-- url     : https://prove2.me/submissions/6b1b46e8-9eb3-4851-940e-d226ce2a6da1

import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrForm
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
namespace GlobalTheory.CompanionTheory.GrForm
theorem _root_.solution {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) {d j : ℕ} (u : Fin d → ∀ T : C, Φ.A.obj T)
    (hu : ∀ i {T T' : C} (φ : T ⟶ T'), u i T' - (Φ.A.map φ).hom (u i T) ∈ Φ.J.S T')
    (I : Fin j → Fin d) (s : ComposableArrows C j) : wz u I s ∈ (Fil j).S _ := by
  have key : ∀ (S : Finset (Fin j)) (f : Fin j → Φ.A.obj (s.obj (Fin.last j))),
      (∀ k, f k ∈ (Fil 1).S _) → ∏ k ∈ S, f k ∈ (Fil ((S.card : ℕ) : ℤ)).S _ := by
    classical
    intro S f hf
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.card_empty]
      rw [hF.top _ (by simp)]
      trivial
    | insert a S ha ih =>
      have e : (insert a S).card = 1 + S.card := by rw [Finset.card_insert_of_notMem ha, Nat.add_comm]
      rw [Finset.prod_insert ha, e]
      exact hF.mul 1 S.card _ (by simpa using hf a) ih
  have := key Finset.univ (fun k => (Φ.A.map (s.map (homOfLE (Fin.le_last k.succ)))).hom
    (u (I k) (s.obj k.succ) -
      (Φ.A.map (s.map (homOfLE (Fin.castSucc_lt_succ (i := k)).le))).hom (u (I k) (s.obj k.castSucc))))
    (fun k => by
      rw [hF.one]
      exact Φ.J.map_mem _ (hu _ _))
  simpa [wz] using this
end GlobalTheory.CompanionTheory.GrForm
