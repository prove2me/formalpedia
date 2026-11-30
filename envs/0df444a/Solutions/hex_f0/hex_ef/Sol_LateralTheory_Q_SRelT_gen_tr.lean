-- Prove2me | solution 1 for LateralTheory.Q.SRelT.gen_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:23:59.367879+00:00
-- url     : https://prove2.me/submissions/b156f978-653e-48ca-a241-c21404a334be

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_4a.hex_42.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
import Definitions.hex_35.hex_84.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf
import Theorems.hex_dc.hex_41.Thm_LateralTheory_Q_SRelT_gen_epi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.Q LateralTheory.Q.SRelT
open UpperTheory.V.ZK
open CategoryTheory Limits groupHomology
variable (k : Type) [CommRing k] {G : Type} [Group G] {q : ℕ} [NeZero q] (p : G →* Multiplicative (ZMod q))
namespace LateralTheory.Q.SRelT
theorem _root_.solution [Finite G] (hp : Function.Surjective p) (n a : ℕ)
    (h : Gen (groupHomology (Rep.trivial k p.ker k) n) a) : Gen (groupHomology (Rep.of (tr k p)) n) a := by
  classical
  exact gen_epi ((indIso p.ker (Rep.trivial k p.ker k) n).symm ≪≫
    (functor k G n).mapIso (Rep.indCoindIso (Rep.trivial k p.ker k) ≪≫ (trIso k p hp).symm)).hom h
end LateralTheory.Q.SRelT
