-- Prove2me | solution 1 for GlobalTheory.TruncKer.PlaceAdd.isIwasawa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T17:38:43.685909+00:00
-- url     : https://prove2.me/submissions/4c9ecb8f-4bc9-4c02-be9d-c6891d02c6f9

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_2d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaDecompositionAdelicStatement
import Definitions.hex_41.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncationFamilyPlaceAdditive
import Theorems.hex_66.hex_8c.Thm_GlobalTheory_Doubling_isIwasawa_of_isCompact
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_c5.hex_bd.Thm_GlobalTheory_T_iwasawa_decomposition_adelic
import Theorems.hex_05.hex_91.Thm_GlobalTheory_TruncKer_WittFrame_IsGood_isCompact
import Theorems.hex_75.hex_ab.Thm_GlobalTheory_TruncKer_continuous_absChi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open scoped NNReal
open GlobalTheory GlobalTheory.TruncKer GlobalTheory.TruncKer.PlaceAdd
variable {D : D7} {V : HSp D} {Φ : WittFrame V} {L : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)}
  {a : GL (Fin V.rank) (TensorProduct D.host.F (AF D.host.F) D.host.E)}
namespace GlobalTheory.TruncKer.PlaceAdd
theorem _root_.solution (hg : Φ.IsGood D.sp.cm L a) (i : Fin (wittIndex V)) :
    Doubling.IsIwasawa (absChi Φ i) (levelAll D.sp.cm.sig V.gram L a) := by
  have := Doubling.t2Space_adeleRing' (F := D.host.F)
  exact Doubling.isIwasawa_of_isCompact (Φ.flag0.isClosed_par _ _) (continuous_absChi i) hg.isCompact
    (GlobalTheory.T.iwasawa_decomposition_adelic D V Φ L a hg)
end GlobalTheory.TruncKer.PlaceAdd
