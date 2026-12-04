-- Prove2me | Theorems.hex_20.hex_b7.Thm_GlobalTheory_TruncKer_RadInv_absChi_eq_one_of_mem_unip
-- name    : GlobalTheory.TruncKer.RadInv.absChi_eq_one_of_mem_unip
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:16:36.790794+00:00
-- url     : https://prove2.me/theorems/20b7732b-cad3-53c0-a3a9-52f8240b274f
-- title:
--   Rad Inv: abs Chi eq one of mem unip
-- statement:
--   The Rad Inv construction uses the abs Chi eq one of mem unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TruncationFamilyUnipotentInvariant.lean#L124-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TruncationFamilyUnipotentInvariant.lean#L124-L131

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_ab.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncationFamilyUnipotentInvariant
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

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
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab unipRad IsIsotropic diagH)
open scoped NNReal TensorProduct
open GlobalTheory GlobalTheory.TruncKer GlobalTheory.TruncKer.RadInv
variable {D : D7} {V : HSp D}

theorem GlobalTheory.TruncKer.RadInv.absChi_eq_one_of_mem_unip (Φ : WittFrame V) (p : PA Φ.flag0)
    (hp : (p : GA D V) ∈ Φ.flag0.unip D.sp.cm (AF D.host.F)) (i : Fin (wittIndex V)) : absChi Φ i p = 1 := by sorry
