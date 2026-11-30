-- Prove2me | Theorems.hex_3a.hex_63.Thm_GlobalTheory_T_glMap_standardLattice_eq_iff_mem_GLint_adic
-- name    : GlobalTheory.T.glMap_standardLattice_eq_iff_mem_GLint_adic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:26:51.157754+00:00
-- url     : https://prove2.me/theorems/3a639af6-bb1d-5556-ba82-1c73d54562b0
-- title:
--   T: gl Map standard Lattice eq iff mem GLint adic
-- statement:
--   The T construction uses the gl Map standard Lattice eq iff mem GLint adic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GlMapStandardLatticeEqIffMemGLintAdicStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GlMapStandardLatticeEqIffMemGLintAdicStatement.lean#L9-L10

import Mathlib
import Definitions.hex_bd.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlMapStandardLatticeEqIffMemGLintAdic
import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlMapStandardLatticeEqIffMemGLintAdicStatement
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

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

theorem GlobalTheory.T.glMap_standardLattice_eq_iff_mem_GLint_adic : ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) (g : GL (Fin n) (w.adicCompletion E)), glMap g (std (w.adicCompletionIntegers E) (w.adicCompletion E) n).1 = (std (w.adicCompletionIntegers E) (w.adicCompletion E) n).1 ↔ g ∈ GLint (Fin n) (Ov E w) := by sorry
