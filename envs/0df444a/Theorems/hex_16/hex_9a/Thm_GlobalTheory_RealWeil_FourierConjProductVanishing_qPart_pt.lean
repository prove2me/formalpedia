-- Prove2me | Theorems.hex_16.hex_9a.Thm_GlobalTheory_RealWeil_FourierConjProductVanishing_qPart_pt
-- name    : GlobalTheory.RealWeil.FourierConjProductVanishing.qPart_pt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:13:44.369242+00:00
-- url     : https://prove2.me/theorems/169acb7c-4bf7-59b0-8559-c870eb10e05c
-- title:
--   Fourier Conj Product Vanishing: q Part pt
-- statement:
--   The Fourier Conj Product Vanishing construction uses the q Part pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurEquivariantIsometryScalar.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurEquivariantIsometryScalar.lean#L44-L45

import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_56.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurEquivariantIsometryScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open MeasureTheory GlobalTheory.RealWeil
noncomputable section
open Complex
open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace Real FourierTransform ContDiff SchwartzMap
open GlobalTheory GlobalTheory.RealWeil GlobalTheory.RealWeil.FourierConjProductVanishing
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {l : Type} [Fintype l]

theorem GlobalTheory.RealWeil.FourierConjProductVanishing.qPart_pt (p q : EuclideanSpace ℝ l) : qPart (pt p q) = q := by sorry
