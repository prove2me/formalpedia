-- Prove2me | Theorems.hex_24.hex_7b.Thm_GroundTheory_ProfCoh_exists_algEquiv_of_placeOfAlgHom_eq
-- name    : GroundTheory.ProfCoh.exists_algEquiv_of_placeOfAlgHom_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:47:49.219606+00:00
-- url     : https://prove2.me/theorems/247be268-1830-513b-ab7c-27152a597398
-- title:
--   Prof Coh: exists alg Equiv of place Of Alg Hom eq
-- statement:
--   The Prof Coh construction uses the exists alg Equiv of place Of Alg Hom eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L186-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L186-L195

import Mathlib
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Definitions.hex_f7.hex_d2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_IsScalarTowerFiniteSubfieldAlgebraicClosure
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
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
open scoped TensorProduct
universe u
noncomputable section
variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {v : HeightOneSpectrum (𝓞 F)}
variable (j : L →ₐ[F] AlgebraicClosure (v.adicCompletion F))

theorem GroundTheory.ProfCoh.exists_algEquiv_of_placeOfAlgHom_eq (j j' : L →ₐ[F] AlgebraicClosure (v.adicCompletion F))
    (h : placeOfAlgHom j = placeOfAlgHom j') :
    ∃ g : Gal(AlgebraicClosure (v.adicCompletion F) / v.adicCompletion F), ∀ x, j' x = g (j x) := by sorry
