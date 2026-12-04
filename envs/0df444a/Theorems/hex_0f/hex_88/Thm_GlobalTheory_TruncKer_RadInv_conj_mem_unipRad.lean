-- Prove2me | Theorems.hex_0f.hex_88.Thm_GlobalTheory_TruncKer_RadInv_conj_mem_unipRad
-- name    : GlobalTheory.TruncKer.RadInv.conj_mem_unipRad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:17:53.087693+00:00
-- url     : https://prove2.me/theorems/0f88f094-4e9a-5894-8222-049dad0a707f
-- title:
--   Rad Inv: conj mem unip Rad
-- statement:
--   The Rad Inv construction uses the conj mem unip Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TruncationFamilyUnipotentInvariant.lean#L104-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TruncationFamilyUnipotentInvariant.lean#L104-L122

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

theorem GlobalTheory.TruncKer.RadInv.conj_mem_unipRad {γ : GF V} {A B : Submodule D.host.E V.V}
    (h1 : ∀ x ∈ A, ratAct D.sp.cm V γ x ∈ B) (h2 : ∀ x ∈ B, ratAct D.sp.cm V γ⁻¹ x ∈ A)
    {n : GA D V} (hn : n ∈ unipRad D.sp.cm V (AF D.host.F) A) :
    rat V γ * n * (rat V γ)⁻¹ ∈ unipRad D.sp.cm V (AF D.host.F) B := by sorry
