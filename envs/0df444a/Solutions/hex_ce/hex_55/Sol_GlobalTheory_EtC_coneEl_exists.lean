-- Prove2me | solution 1 for GlobalTheory.EtC.coneEl_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:25:30.162131+00:00
-- url     : https://prove2.me/submissions/a21f8dac-9e23-4b8a-b1f3-560fe6185c48

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_30.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeMapFApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory.EtC.ConeEl
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (T : Type 1) [Category.{0} T] (C D : T ⥤ AbCx) (φ : C ⟶ D), ∃ (K : T ⥤ AbCx) (p : ∀ n : ℤ, term K n ⟶ term C (n + 1)) (q : ∀ n : ℤ, term K n ⟶ term D n), (∀ n U, Function.Bijective (fun x : (K.obj U).X n => ((p n).app U x, (q n).app U x))) ∧ ∀ n U (x : (K.obj U).X n), (p (n + 1)).app U ((K.obj U).d n (n + 1) x) = - (C.obj U).d (n + 1) (n + 1 + 1) ((p n).app U x) ∧ (q (n + 1)).app U ((K.obj U).d n (n + 1) x) = (φ.app U).f (n + 1) ((p n).app U x) + (D.obj U).d n (n + 1) ((q n).app U x) := by
  intro T _ C D φ
  refine ⟨cone φ, coneFst φ, coneSnd φ, fun n U => ?_, fun n U x => ?_⟩
  · refine ⟨fun x y h => ?_, fun y => ⟨(y.1, y.2), rfl⟩⟩
    exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  · have hd : (cone φ |>.obj U).d n (n + 1) = coneD φ U n := CochainComplex.of_d (fun n => AddCommGrpCat.of ((C.obj U).X (n + 1) × (D.obj U).X n)) (coneD φ U) n
    constructor
    · change ((cone φ |>.obj U).d n (n + 1) x).1 = _
      rw [hd]; rfl
    · change ((cone φ |>.obj U).d n (n + 1) x).2 = _
      rw [hd]; rfl
end GlobalTheory.EtC
