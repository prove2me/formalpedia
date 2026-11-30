-- Prove2me | Theorems.hex_30.hex_1d.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_kappa_nonneg__aa089eac1f2c
-- name    : P2M_Formalism_MainNotions_G_LatticeSystems_kappa_nonneg__aa089eac1f2c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:20:41.475548+00:00
-- url     : https://prove2.me/theorems/301d7837-35c1-5fa3-aa3d-19774b198ccc
-- title:
--   P2 M Formalism Main Notions G Lattice Systems kappa nonneg  aa089eac1f2c: P2 M Formalism Main Notions G Lattice Systems kappa nonneg  aa089eac1f2c
-- statement:
--   The P2 M Formalism Main Notions G Lattice Systems kappa nonneg  aa089eac1f2c construction uses the P2 M Formalism Main Notions G Lattice Systems kappa nonneg  aa089eac1f2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L452-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L452-L455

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
open Formalism.MainNotions.G

theorem P2M_Formalism_MainNotions_G_LatticeSystems_kappa_nonneg__aa089eac1f2c {p : ℕ} (G : GAtP p) (v : Fin G.P.nV) (t Dd cStar : ℕ) (κ : ℝ)
    (h : LPprime (W := G.P.W v) (Qq := G.P.Qq v) (O := G.O) (Kf := G.Kf) p (G.P.n' v) (G.P.ι v) (G.P.σ v)
      G.P.w G.P.r (G.P.lam0 v) t Dd κ cStar) : 0 ≤ κ := by sorry

alias «Formalism».«MainNotions».«G».«LatticeSystems».«kappa_nonneg'» := P2M_Formalism_MainNotions_G_LatticeSystems_kappa_nonneg__aa089eac1f2c
