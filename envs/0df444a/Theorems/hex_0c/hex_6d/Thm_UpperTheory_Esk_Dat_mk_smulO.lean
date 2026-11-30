-- Prove2me | Theorems.hex_0c.hex_6d.Thm_UpperTheory_Esk_Dat_mk_smulO
-- name    : UpperTheory.Esk.Dat.mk_smulO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:20:51.303063+00:00
-- url     : https://prove2.me/theorems/0c6d007d-d421-447b-ad00-5d3c4c9e6daf
-- title:
--   Dat: mk smul O
-- statement:
--   The Dat construction uses the mk smul O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/MultivariableReproducingFormula.lean#L94-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/MultivariableReproducingFormula.lean#L94-L94

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.Dat
variable {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf)

theorem UpperTheory.Esk.Dat.mk_smulO (γ : GL (Fin 2) F) (x : Gf) : (γ : PG F) • (show D.Om from (x : Gf ⧸ D.H)) = ((D.j γ * x : Gf) : Gf ⧸ D.H) := by sorry
