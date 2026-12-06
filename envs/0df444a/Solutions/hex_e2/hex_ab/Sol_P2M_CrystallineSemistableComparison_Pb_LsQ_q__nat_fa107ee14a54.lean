-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_Pb_LsQ_q__nat_fa107ee14a54
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:41:45.764777+00:00
-- url     : https://prove2.me/submissions/346e36c3-9027-42c9-b3e9-de776fc3ba45

import Mathlib
import Definitions.hex_69.hex_35.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_RedMk
import Definitions.hex_99.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatThickeningQuotientStatement
import Definitions.hex_fd.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_Functor
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsQ
open CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb.LsG
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O]
  {F : B.Fn O} {ρ : O →+* k} {n : ℕ} (hn : n ≠ 0)
namespace CrystallineSemistableComparison.Pb.LsQ
theorem _root_.solution {T T' : Thick (Wc.L l F ρ (n + 1))} (f : T ⟶ T') :
    qα hn T ≫ (Wc.redM l F ρ n).functor.map ((qF hn).map f) = f ≫ qα hn T' :=
  Thick.Hom.ext (RingHom.ext fun _ => rfl) (funext fun j => j.elim)
end CrystallineSemistableComparison.Pb.LsQ
