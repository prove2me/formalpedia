-- Prove2me | solution 1 for CrystallineSemistableComparison.B.P.fib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:33:23.678219+00:00
-- url     : https://prove2.me/submissions/1cb67631-b017-48ab-962a-318833776653

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_0a.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FResLe
import Definitions.hex_5e.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FibInit
import Theorems.hex_77.hex_10.Thm_CrystallineSemistableComparison_B_fib_aug
import Theorems.hex_e3.hex_08.Thm_CrystallineSemistableComparison_B_P_res_le
import Theorems.hex_bc.hex_f9.Thm_CrystallineSemistableComparison_P_rel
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
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
namespace CrystallineSemistableComparison.B.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R} (m : Mor F F' (RingHom.id R)) (s : R), (∀ T : C, (cx (StructuredArrow.proj T m.G ⋙ F')).ResUpTo s (aug (StructuredArrow.proj T m.G ⋙ F') fun x => (m.τ x.right) ∘ₗ (F.map x.hom).hom)) → ∀ n, IsoLe (s ^ (2 * n + 3)) n m := by
  intro R _ C _ C' _ F F' m s hT n
  have key : ∀ (T : C) q, UpTo s ((relMor (𝟭 C) m T).pull q) := by
    intro T
    refine (CrystallineSemistableComparison.B.P.res_le _ _ (relMor (𝟭 C) m T) _ (CrystallineSemistableComparison.B.fib_init T) s).1 ?_
    rw [CrystallineSemistableComparison.B.fib_aug m T]
    exact hT T
  intro j hj
  have h1 := CrystallineSemistableComparison.P.rel (𝟭 C) m s j (fun i q _ => key i q)
  obtain ⟨k, rfl⟩ : ∃ k, n = j + k := ⟨n - j, by omega⟩
  have e : s ^ (2 * (j + k) + 3) = s ^ (2 * j + 3) * s ^ (2 * k) := by rw [← pow_add]; ring_nf
  rw [e]
  exact (CrystallineSemistableComparison.P.upTo_alg (m.pull j) LinearMap.id _ _).2.2.2.1 h1
end CrystallineSemistableComparison.B.P
