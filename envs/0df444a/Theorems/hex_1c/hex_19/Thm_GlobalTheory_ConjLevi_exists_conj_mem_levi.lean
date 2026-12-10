-- Prove2me | Theorems.hex_1c.hex_19.Thm_GlobalTheory_ConjLevi_exists_conj_mem_levi
-- name    : GlobalTheory.ConjLevi.exists_conj_mem_levi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T06:47:30.93104+00:00
-- url     : https://prove2.me/theorems/1c1971a4-9b0f-5e0d-af52-e19476a47fe1
-- title:
--   Conj Levi: exists conj mem levi
-- statement:
--   The Conj Levi construction uses the exists conj mem levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjMemStandardLeviOfReducibleCharpoly.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjMemStandardLeviOfReducibleCharpoly.lean#L27-L41

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticTraceFromModelStatement
import Definitions.hex_d8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularSemisimpleUnitaryDataOfRegularStatement
import Definitions.hex_cd.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitFactorRegularSemisimpleReducibleStatement
import Definitions.hex_d2.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicIdempotentOfSplitFactorStatement
import Definitions.hex_70.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicIdempotentGivesDualStableSubspacesStatement
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualBasesIsotropicSubspacesDualityStatement
import Definitions.hex_8c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryCarryHyperbolicFamilyWittFrameStatement
import Definitions.hex_a1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemStandardLeviWittFrameStatement
import Definitions.hex_a5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjMemStandardLeviOfReducibleCharpoly
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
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
open GlobalTheory.TruncKer GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt GlobalTheory.Chamber GlobalTheory.Cusp
open GlobalTheory GlobalTheory.ConjLevi

theorem GlobalTheory.ConjLevi.exists_conj_mem_levi : ∀ {D : D7} {V : HSp D}, 0 < V.rank → GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms.RegularSemisimple → ∀ (Φ : WittFrame V) (γ : GF V), IsRegSS γ.1.1 → ¬ Irreducible γ.1.1.charpoly → ¬ IsNonFieldAniso D.sp.cm.sig V.gram γ.1.1 → ∃ (g : GF V) (P : Finset (SV (wittIndex V))), IsPar P ∧ P.Nonempty ∧ rat V (g * γ * g⁻¹) ∈ Φ.levi D.sp.cm (AF D.host.F) P := by sorry
