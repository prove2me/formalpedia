-- Prove2me | Theorems.hex_1e.hex_1a.Thm_PositivityTheory_RgJS_LocalizationEmbedding_mem_range_emb
-- name    : PositivityTheory.RgJS.LocalizationEmbedding.mem_range_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:19.072219+00:00
-- url     : https://prove2.me/theorems/1e1a05bd-f534-5319-b5c2-9627f2867b22
-- title:
--   Localization Embedding: mem range emb
-- statement:
--   The Localization Embedding construction uses the mem range emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PaddingMonotonicity/CauchyLocalOfCauchy.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PaddingMonotonicity/CauchyLocalOfCauchy.lean#L90-L93

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PaddingMonotonicity_CauchyLocalOfCauchy
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.LocalizationEmbedding

theorem PositivityTheory.RgJS.LocalizationEmbedding.mem_range_emb {k : ℕ} {l : Fin k → ℤ} (h : Antitone l ∧ ∀ i, 0 ≤ l i) : l ∈ Set.range (emb (k := k)) := by sorry
