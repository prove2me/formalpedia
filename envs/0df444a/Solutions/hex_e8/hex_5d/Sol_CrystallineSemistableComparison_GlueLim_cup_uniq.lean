-- Prove2me | solution 1 for CrystallineSemistableComparison.GlueLim.cup_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:42:53.409646+00:00
-- url     : https://prove2.me/submissions/a70896fe-1f79-47a9-8f3c-d7bf9caf142d

import Mathlib
import Definitions.hex_02.hex_71.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimAlg
import Definitions.hex_bd.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ActSmul
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueLim
variable {R : Type} [CommRing R] {Γ : Type} (S : ℕ → Sys.{1} R) {σ : Γ → R →+* R} (act : ∀ j g, Sys.Hom (S j) (S j) (σ g))
variable (one : ∀ n, (S 0).M n) (cup : ∀ n i j, (S i).M n → (S j).M n → (S (i + j)).M n)
namespace CrystallineSemistableComparison.GlueLim
theorem _root_.solution {i j : ℕ} (x : (limAlg S act one cup).N i) (y : (limAlg S act one cup).N j)
    (z z' : (limAlg S act one cup).N (i + j)) (hz : (limAlg S act one cup).cup x y z) (hz' : (limAlg S act one cup).cup x y z') :
    z = z' :=
  Subtype.ext (funext fun n => (hz n).trans (hz' n).symm)
end CrystallineSemistableComparison.GlueLim
