-- Prove2me | Theorems.hex_3a.hex_4e.Thm_GlobalTheory_CompanionTheory_HCCusp_Rcusp_io_of_fixed
-- name    : GlobalTheory.CompanionTheory.HCCusp.Rcusp_io_of_fixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:23:11.943951+00:00
-- url     : https://prove2.me/theorems/3a4e1505-40e2-5fa5-bc38-b380d7029a7d
-- title:
--   HCCusp: Rcusp io of fixed
-- statement:
--   The HCCusp construction uses the Rcusp io of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IteratedDerivOneP.lean#L274-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IteratedDerivOneP.lean#L274-L283

import Mathlib
import Definitions.hex_4d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IoInjective
import Definitions.hex_63.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOfCommute
import Definitions.hex_a8.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivativeSkewAdjointCuspFormsStatement
import Definitions.hex_04.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraSpannedByCompactAndFrameStatement
import Definitions.hex_29.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteCoefficientSpaceAnnihilatingPolynomialStatement
import Definitions.hex_92.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOperatorBoundedByPolynomialRootsStatement
import Definitions.hex_76.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CuspTranslateBoundedByDerivativeStatement
import Definitions.hex_b6.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanNeighbourhoodExpSurjectiveStatement
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_36.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IteratedDerivOneP
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct Topology InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCCusp
open GlobalTheory.Cusp GlobalTheory.Mem.AutSpace GlobalTheory.Published.AutFin GlobalTheory.SmoothForms
variable {D : D7} {θ : GlobalTheory.Mem.Th.InfF D} {V : HSp D}

theorem GlobalTheory.CompanionTheory.HCCusp.Rcusp_io_of_fixed (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (hθ : IsInfFam θ)
    (φ : Mc θ V) (k : GA D V) (hk : ∀ g, φ.1 (g * k) = φ.1 g) : Rcusp V μ k (io μ hθ φ) = io μ hθ φ := by sorry
