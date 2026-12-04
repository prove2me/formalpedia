-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCris.pk_toB_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:29:38.02491+00:00
-- url     : https://prove2.me/submissions/1420db24-1394-40b9-b1d6-a828f7cf247c

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_7e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSub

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
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCris
variable (l : ℕ) [Fact l.Prime]
local notation "𝔸" => Localization.Away (l : AInf ℂ_[l] l)
namespace GlobalTheory.CompanionTheory.LatCris
theorem _root_.solution (k : ℕ) (w : AInf ℂ_[l] l) :
    pk l k (toBDeRhamPlus (normInteger ℂ_[l]) l (algebraMap (AInf ℂ_[l] l) 𝔸 w)) = fk l k w := rfl
end GlobalTheory.CompanionTheory.LatCris
