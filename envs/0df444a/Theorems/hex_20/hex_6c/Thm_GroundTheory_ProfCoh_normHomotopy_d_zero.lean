-- Prove2me | Theorems.hex_20.hex_6c.Thm_GroundTheory_ProfCoh_normHomotopy_d_zero
-- name    : GroundTheory.ProfCoh.normHomotopy_d_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:48.132559+00:00
-- url     : https://prove2.me/theorems/206c698f-7224-5152-9321-612888276df6
-- title:
--   Prof Coh: norm Homotopy d zero
-- statement:
--   The Prof Coh construction uses the norm Homotopy d zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/NormHomotopy.lean#L200-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/NormHomotopy.lean#L200-L212

import Mathlib
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs
import Definitions.hex_4b.hex_fd.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CupLeibniz
import Definitions.hex_8b.hex_fc.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_Acyclic
import Definitions.hex_cd.hex_73.Def_GroundTheory_ProfiniteCohomology_RealPlaces_NormHomotopy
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
open CategoryTheory MonoidalCategory groupCohomology
universe u
variable {k F : Type u} [CommRing k] [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Fintype F] {X Y Z : Rep.{u} k F} [IsDiscreteRep X] [IsDiscreteRep Y] [IsDiscreteRep Z]
  (μ : X ⊗ Y ⟶ Z)

theorem GroundTheory.ProfCoh.normHomotopy_d_zero (e : X) (z : (cochainsComplex Y).X 0) :
    normHomotopy μ rfl e (((cochainsComplex Y).d 0 1).hom z) =
      cupPairingCochains μ (zero_add 0) (zeroCochain X (X.ρ.norm e)) z -
        zeroCochain Z (Z.ρ.norm (μ.hom ((e ⊗ₜ[k] cochainOf Y z (fun i => i.elim0) :
          (X ⊗ Y : Rep k F))))) := by sorry
