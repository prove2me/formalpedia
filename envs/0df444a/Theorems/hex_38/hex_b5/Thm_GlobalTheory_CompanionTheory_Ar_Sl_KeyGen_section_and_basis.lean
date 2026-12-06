-- Prove2me | Theorems.hex_38.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyGen_section_and_basis
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.KeyGen.section_and_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:18:03.985644+00:00
-- url     : https://prove2.me/theorems/38b5b5d1-2615-5c52-abc7-d01268bf598b
-- title:
--   Key Gen: section and basis
-- statement:
--   The Key Gen construction uses the section and basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NonvanishingSectionFieldExt.lean#L27-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NonvanishingSectionFieldExt.lean#L27-L98

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LeWchartOne
import Definitions.hex_d1.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqZeroOfSmulEqZero
import Definitions.hex_83.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolarizedDataFieldExtensionStatement
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_e2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNonzeroSectionPpDataStatement
import Definitions.hex_9e.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionModuleDivisibleAtPrimeStatement
import Definitions.hex_27.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionModuleBoundedDenominatorStatement
import Definitions.hex_ed.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonzeroSectionGenericFibreStatement
import Definitions.hex_af.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSectionNotInSetStatement
import Definitions.hex_89.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionModuleFieldExtMapStatement
import Definitions.hex_c6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalExtensionProjectiveModuleStatement
import Definitions.hex_70.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonvanishingSectionFieldExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyGen GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyGen

theorem GlobalTheory.CompanionTheory.Ar.Sl.KeyGen.section_and_basis : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L), 1 ≤ D.g → ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (D' : PPData H L') (_ : D.Ext D') (s : Out.H0 D'.t.PP.L 1) (e : Fin D'.g → D'.B.carrier), KeyDeg.NonVan D'.t.G.hom s ∧ LinearIndependent (𝓞 L') e ∧ Submodule.span (𝓞 L') (Set.range e) = ⊤ := by sorry
