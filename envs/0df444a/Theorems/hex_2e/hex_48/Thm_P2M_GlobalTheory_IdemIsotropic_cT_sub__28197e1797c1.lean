-- Prove2me | Theorems.hex_2e.hex_48.Thm_P2M_GlobalTheory_IdemIsotropic_cT_sub__28197e1797c1
-- name    : P2M_GlobalTheory_IdemIsotropic_cT_sub__28197e1797c1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:41:40.8016+00:00
-- url     : https://prove2.me/theorems/2e488de1-be3e-5160-a79c-d8b6b4c47278
-- title:
--   P2 M Global Theory Idem Isotropic c T sub  28197e1797c1: P2 M Global Theory Idem Isotropic c T sub  28197e1797c1
-- statement:
--   The P2 M Global Theory Idem Isotropic c T sub  28197e1797c1 construction uses the P2 M Global Theory Idem Isotropic c T sub  28197e1797c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicIdempotentGivesDualStableSubspaces.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicIdempotentGivesDualStableSubspaces.lean#L49-L51

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticTraceFromModelStatement
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_6a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicIdempotentGivesDualStableSubspaces
import Theorems.hex_1e.hex_d9.Thm_P2M_GlobalTheory_LeviIntegral_cT_sub__1449d41711c9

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
open GlobalTheory.TruncKer GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt GlobalTheory.Chamber GlobalTheory.Cusp
open scoped TensorProduct
open GlobalTheory GlobalTheory.IdemIsotropic
open Matrix Formalism.UG
variable {D : D7}

theorem P2M_GlobalTheory_IdemIsotropic_cT_sub__28197e1797c1 {A : Type} [CommRing A] {n : Type} (σ : A →+* A) (M N : Matrix n n A) :
    cT σ (M - N) = cT σ M - cT σ N := by sorry

alias «GlobalTheory».«IdemIsotropic».«cT_sub'» := P2M_GlobalTheory_IdemIsotropic_cT_sub__28197e1797c1
