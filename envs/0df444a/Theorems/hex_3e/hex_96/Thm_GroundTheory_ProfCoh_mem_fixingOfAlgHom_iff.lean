-- Prove2me | Theorems.hex_3e.hex_96.Thm_GroundTheory_ProfCoh_mem_fixingOfAlgHom_iff
-- name    : GroundTheory.ProfCoh.mem_fixingOfAlgHom_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:51:52.205287+00:00
-- url     : https://prove2.me/theorems/3e96cc49-e6cf-58de-9dde-b296483c03d6
-- title:
--   Prof Coh: mem fixing Of Alg Hom iff
-- statement:
--   The Prof Coh construction uses the mem fixing Of Alg Hom iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangeMackey.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangeMackey.lean#L90-L92

import Mathlib
import Definitions.hex_53.hex_a7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeDefs
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
import Definitions.hex_09.hex_97.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_CompactSupport
import Definitions.hex_36.hex_c3.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeMackey
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.SemiLocal
universe u
noncomputable section
variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {v : HeightOneSpectrum (𝓞 F)} (j : L →ₐ[F] AlgebraicClosure (v.adicCompletion F))
omit [NumberField L]

theorem GroundTheory.ProfCoh.mem_fixingOfAlgHom_iff (σ : Gal(AlgebraicClosure (v.adicCompletion F) / v.adicCompletion F)) :
    σ ∈ fixingOfAlgHom j ↔ ∀ l, σ (j l) = j l := by sorry
