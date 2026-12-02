-- Prove2me | Theorems.hex_0e.hex_2c.Thm_P2M_GroundTheory_Arith_SchemeCoh_range_kernel___cokernel___app_b5955bd6202c
-- name    : P2M_GroundTheory_Arith_SchemeCoh_range_kernel___cokernel___app_b5955bd6202c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:25:25.638645+00:00
-- url     : https://prove2.me/theorems/0e2cf0cd-28b5-542c-9d1f-47f6073850de
-- title:
--   P2 M Ground Theory Arith Scheme Coh range kernel   cokernel   app b5955bd6202c: P2 M Ground Theory Arith Scheme Coh range kernel   cokernel   app b5955bd6202c
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh range kernel   cokernel   app b5955bd6202c construction uses the P2 M Ground Theory Arith Scheme Coh range kernel   cokernel   app b5955bd6202c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/HasFiniteBiproductsModules.lean#L96-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/HasFiniteBiproductsModules.lean#L96-L109

import Mathlib
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}

theorem P2M_GroundTheory_Arith_SchemeCoh_range_kernel___cokernel___app_b5955bd6202c {P G : X.Modules} (f : P ⟶ G) [P.IsQuasicoherent]
    [G.IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V) :
    Set.range ((kernel.ι (cokernel.π f)).app V) = Set.range (f.app V) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«range_kernel_ι_cokernel_π_app» := P2M_GroundTheory_Arith_SchemeCoh_range_kernel___cokernel___app_b5955bd6202c
