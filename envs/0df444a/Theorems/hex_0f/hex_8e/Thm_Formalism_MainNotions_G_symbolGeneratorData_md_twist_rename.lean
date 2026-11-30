-- Prove2me | Theorems.hex_0f.hex_8e.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_twist_rename
-- name    : Formalism.MainNotions.G.symbolGeneratorData.md_twist_rename
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:56:21.908136+00:00
-- url     : https://prove2.me/theorems/0f8ee681-b885-5d53-b5f1-e43d74767d6d
-- title:
--   symbol Generator Data: md twist rename
-- statement:
--   The symbol Generator Data construction uses the md twist rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/MdWeightMapDomain.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/MdWeightMapDomain.lean#L15-L29

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {R : Type} [CommRing R] {ι ι' : Type} {n : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.md_twist_rename (e : ι → ι') (LL : Letters ι) (LL' : Letters ι') (S : Set ι) (S' : Set ι')
    (hv : ∀ i, LL'.vec (e i) = LL.vec i) (hS : ∀ i, e i ∈ S' ↔ i ∈ S) (jj : Fin n) (G : MvPolynomial (ι × Fin n) R) :
    twistSub LL' S' jj (rename (fun v : ι × Fin n => (e v.1, v.2)) G) =
      rename (fun v : ι × Fin n => (e v.1, v.2)) (twistSub LL S jj G) := by sorry
