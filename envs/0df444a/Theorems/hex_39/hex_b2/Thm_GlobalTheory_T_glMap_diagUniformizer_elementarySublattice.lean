-- Prove2me | Theorems.hex_39.hex_b2.Thm_GlobalTheory_T_glMap_diagUniformizer_elementarySublattice
-- name    : GlobalTheory.T.glMap_diagUniformizer_elementarySublattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:55:57.102293+00:00
-- url     : https://prove2.me/theorems/39b2f0e0-ddae-52e4-95d9-b45e7ccdc5f5
-- title:
--   T: gl Map diag Uniformizer elementary Sublattice
-- statement:
--   The T construction uses the gl Map diag Uniformizer elementary Sublattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GlMapDiagUniformizerElementarySublatticeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GlMapDiagUniformizerElementarySublatticeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_70.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlMapDiagUniformizerElementarySublattice
import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ea.hex_88.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlMapDiagUniformizerElementarySublatticeStatement
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LatHecke Formalism.UG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.glMap_diagUniformizer_elementarySublattice : ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) (ϖ : w.adicCompletion E), IsUnifV E w ϖ → ∀ (S : Finset (Fin n)) (d : GL (Fin n) (w.adicCompletion E)), (d : Matrix (Fin n) (Fin n) (w.adicCompletion E)) = Matrix.diagonal (fun i => if i ∈ S then ϖ else 1) → haveI := GlobalTheory.RowSatakeBound.finite_residue w; glMap d (std (w.adicCompletionIntegers E) (w.adicCompletion E) n).1 ∈ Subtype.val '' subElem S.card (std (w.adicCompletionIntegers E) (w.adicCompletion E) n) := by sorry
