-- Prove2me | Theorems.hex_43.hex_2f.Thm_GroundTheory_Global_mem_idealFiniteAdeles_iff_ord
-- name    : GroundTheory.Global.mem_idealFiniteAdeles_iff_ord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:02.257502+00:00
-- url     : https://prove2.me/theorems/432f8ec7-ce48-5172-91a5-60f71875b111
-- title:
--   Global: mem ideal Finite Adeles iff ord
-- statement:
--   The Global construction uses the mem ideal Finite Adeles iff ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L115-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L115-L124

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup WithZero

theorem GroundTheory.Global.mem_idealFiniteAdeles_iff_ord (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (b : FiniteAdeleRing (𝓞 K) K) ∈ idealFiniteAdeles L ↔ ∀ v : HeightOneSpectrum (𝓞 K),
      FractionalIdeal.count K v (L : FractionalIdeal (𝓞 K)⁰ K) ≤ ord v (ofFinite b) := by sorry
