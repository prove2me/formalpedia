-- Prove2me | solution 1 for CrystallineSemistableComparison.RelativeAugmentedComplex.terminal_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:55.958872+00:00
-- url     : https://prove2.me/submissions/9bd586bb-6039-44d4-94d8-6d7c10d3d3ed

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_08.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TerminalRes
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_d7.hex_57.Thm_CrystallineSemistableComparison_P_initial
import Theorems.hex_be.hex_51.Thm_CrystallineSemistableComparison_P_prism
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_41.hex_ee.Thm_CrystallineSemistableComparison_P_res_transfer
import Theorems.hex_35.hex_09.Thm_CrystallineSemistableComparison_P_upTo_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.RelativeAugmentedComplex
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.RelativeAugmentedComplex
theorem _root_.solution {D : Type u} [Category.{v} D] (Z : D) (hZ : Limits.IsTerminal Z) (M : ModuleCat.{w} R) :
    (cx ((Functor.const D).obj M)).ResUpTo 1 (aug ((Functor.const D).obj M) fun _ => (LinearMap.id : M →ₗ[R] M)) := by
  let P := (Functor.const (Discrete PUnit.{1})).obj M
  let F := (Functor.const D).obj M
  let a : Mor P F (RingHom.id R) := ⟨(Functor.const D).obj ⟨PUnit.unit⟩, fun _ => LinearMap.id, fun _ _ => rfl⟩
  let b : Mor F P (RingHom.id R) := ⟨(Functor.const _).obj Z, fun _ => LinearMap.id, fun _ _ => rfl⟩
  have hi : Limits.IsInitial (⟨PUnit.unit⟩ : Discrete PUnit.{1}) :=
    Limits.IsInitial.ofUniqueHom (fun _ => 𝟙 _) fun _ _ => Subsingleton.elim _ _
  have h0 := CrystallineSemistableComparison.P.initial P _ hi
  have h1 : ∀ n x, a.pull n (b.pull n x) = x := fun n x => by
    rw [← (CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id R) b a n x).1, ← CrystallineSemistableComparison.P.prism (Mor.id F) (b.comp a)
      ⟨fun T => hZ.from T, fun _ _ _ => hZ.hom_ext _ _⟩ (fun _ _ => rfl) n x]
    exact (CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id R) b a n x).2
  have h2 : ∀ n x, b.pull n (a.pull n x) = x := fun n x => by
    rw [← (CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id R) a b n x).1, ← CrystallineSemistableComparison.P.prism (Mor.id P) (a.comp b)
      ⟨fun T => 𝟙 _, fun _ _ _ => Subsingleton.elim _ _⟩ (fun _ _ => rfl) n x]
    exact (CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id R) a b n x).2
  have h3 : ∀ n, UpTo (1 : R) (a.hom.mapH n) := fun n =>
    (CrystallineSemistableComparison.P.upTo_alg _ (LinearMap.id (R := R)) 1 1).2.2.2.2.2 ⟨Function.LeftInverse.injective (h2 n), Function.RightInverse.surjective (h1 n)⟩
  have h4 := (CrystallineSemistableComparison.P.res_transfer a.hom _ 1 1 h3).1 h0
  rw [one_mul] at h4
  exact h4
end CrystallineSemistableComparison.RelativeAugmentedComplex
