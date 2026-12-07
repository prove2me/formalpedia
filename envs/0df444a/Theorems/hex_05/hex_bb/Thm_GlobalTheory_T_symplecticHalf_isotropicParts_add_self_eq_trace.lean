-- Prove2me | Theorems.hex_05.hex_bb.Thm_GlobalTheory_T_symplecticHalf_isotropicParts_add_self_eq_trace
-- name    : GlobalTheory.T.symplecticHalf_isotropicParts_add_self_eq_trace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:10:10.871476+00:00
-- url     : https://prove2.me/theorems/05bb628b-37d7-50b5-9aef-023ba5bc5a7b
-- title:
--   T: symplectic Half isotropic Parts add self eq trace
-- statement:
--   The T construction uses the symplectic Half isotropic Parts add self eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplecticHalfIsotropicPartsAddSelfEqTraceStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplecticHalfIsotropicPartsAddSelfEqTraceStatement.lean#L11-L12

import Mathlib
import Definitions.hex_48.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticHalfIsotropicPartsAddSelfEqTrace
import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PhaseApply
import Definitions.hex_c7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticHalfIsotropicPartsAddSelfEqTraceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.symplecticHalf_isotropicParts_add_self_eq_trace : ∀ (D : D7) (V W : HSp D) (r : ℕ) (C C' : Matrix (Fin V.rank) (Fin r) D.host.E), GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.adj D C * V.gram * C' = 1 → ∀ u y : Mx D W.rank r, symplOH V W (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.isoPart V W C' u) (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.isoPart V W C y) + symplOH V W (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.isoPart V W C' u) (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.isoPart V W C y) = Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 * (HMul.hMul (GlobalTheory.MixModel.adj y) (HMul.hMul (GlobalTheory.MixModel.gA W) u)).trace) := by sorry
