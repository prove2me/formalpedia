-- Prove2me | Theorems.hex_47.hex_32.Thm_GlobalTheory_IwahoriRel_relation_gl
-- name    : GlobalTheory.IwahoriRel.relation_gl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:11:49.373451+00:00
-- url     : https://prove2.me/theorems/47325af9-04ef-55a0-9eac-0100872381d5
-- title:
--   Iwahori Rel: relation gl
-- statement:
--   The Iwahori Rel construction uses the relation gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdmissibleIrreducibleTorusCharacters.lean#L126-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdmissibleIrreducibleTorusCharacters.lean#L126-L213

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquiv
import Definitions.hex_34.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleIrreducibleTorusCharacters
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.IwahoriRel
open GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep
open GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.ExponentSeparationTwistedDiscreteSeries ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r : ℕ}
variable (k r)

theorem GlobalTheory.IwahoriRel.relation_gl (hI : IwahoriTrace) (hE : ExponentsSeparate) (ϖ : kˣ)
    (hϖ : valuation k (ϖ : k) = uniformizer k)
    [MeasurableSpace (GL (Fin r) k)] [BorelSpace (GL (Fin r) k)] (μ : Measure (GL (Fin r) k)) [μ.IsHaarMeasure]
    (n : ℕ) (N : Fin n → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)]
    (π : ∀ i, Representation ℂ (GL (Fin r) k) (N i)) (hirr : ∀ i, (π i).IsIrreducible)
    (hadm : ∀ i, IsAdmissible (π i)) (d : Fin n → ℂ)
    (hd : ∀ t ∈ strictCone ϖ r, ∀ b : Fin n → ℂ,
      (∀ i, HasTrace μ (π i) (GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.cosetInd t) (b i)) → ∑ i, d i * b i = 0)
    (f : GL (Fin r) k → ℂ) (hf : ∀ x ∈ iwahori k (Fin r), ∀ g, f (x * g) = f g)
    (b : Fin n → ℂ) (hb : ∀ i, HasTrace μ (π i) f (b i)) : ∑ i, d i * b i = 0 := by sorry
