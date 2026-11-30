-- Prove2me | Theorems.hex_45.hex_d7.Thm_Formalism_MainNotions_G_LatticeSystems_jd_actX_mul
-- name    : Formalism.MainNotions.G.LatticeSystems.jd_actX_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:18:46.817113+00:00
-- url     : https://prove2.me/theorems/45d711ff-951c-5c6e-a4b2-45c904d4fc9f
-- title:
--   Lattice Systems: jd act X mul
-- statement:
--   The Lattice Systems construction uses the jd act X mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2674-L2677
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2674-L2677

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 MvPolynomial
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
variable {P} (C : Level P)

theorem Formalism.MainNotions.G.LatticeSystems.jd_actX_mul (γ γ' : C.Γ) : C.actX (γ * γ') = C.actX γ ∘ₗ C.actX γ' := by sorry
