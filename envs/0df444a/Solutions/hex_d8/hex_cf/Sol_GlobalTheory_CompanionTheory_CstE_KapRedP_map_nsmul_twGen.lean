-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CstE.KapRedP.map_nsmul_twGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:28:25.904582+00:00
-- url     : https://prove2.me/submissions/b25e99b3-e4df-4524-9e79-084de41ca5db

import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_c6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapNsmulTwGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CstE GlobalTheory.CompanionTheory.CstE.KapRedP
namespace GlobalTheory.CompanionTheory.CstE.KapRedP
theorem _root_.solution {q : ℕ} (i : ℤ) {U : Scheme.{0}} (ζ : Prim q Γ(U, ⊤)) (c : ℕ) :
    Sec.map (resι _ (tw q i)) (c • twGen i ζ) = c • resGen i ζ :=
  map_nsmul _ _ _
end GlobalTheory.CompanionTheory.CstE.KapRedP
