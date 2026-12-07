-- Prove2me | solution 1 for PositivityTheory.HoweDualityUnitaryAlt.polRe_of2T
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:51:27.279914+00:00
-- url     : https://prove2.me/submissions/62b50c91-4d3a-42e0-b444-1138a1fff49d

import Mathlib
import Definitions.hex_85.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolReOf2T
import Definitions.hex_11.hex_d9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HoweMaximalTori_MaxFinTOfPublished
import Theorems.hex_49.hex_03.Thm_GlobalTheory_CompanionTheory_ThetaK_polRe_of2T


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace PositivityTheory.HoweDualityUnitaryAlt
theorem _root_.solution : PositivityTheory.ThKR.JoinTri → PositivityTheory.HoweDualityUnitaryAlt.MaxFinT → PositivityTheory.ThKF.ArchOp → PositivityTheory.ThKF.ArchLie → PositivityTheory.ThKF.ArchUniq → PositivityTheory.ThKF.PolCount → PositivityTheory.ThKF.CartanConj → PositivityTheory.ThKF.CartanMove → GlobalTheory.ThK.KCoinv → PositivityTheory.ThKF.ILeft → GlobalTheory.ThK.PolRe := GlobalTheory.CompanionTheory.ThetaK.polRe_of2T
end PositivityTheory.HoweDualityUnitaryAlt
