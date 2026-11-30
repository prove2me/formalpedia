-- Prove2me | Theorems.hex_17.hex_25.Thm_Formalism_L2_Pj_isComb_iff
-- name    : Formalism.L2.Pj.isComb_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:29:57.894062+00:00
-- url     : https://prove2.me/theorems/17252411-6585-5112-808e-98a92f91c809
-- title:
--   Pj: is Comb iff
-- statement:
--   The Pj construction uses the is Comb iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SatLeaves.lean#L515-L526
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SatLeaves.lean#L515-L526

import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Module
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {V : Type} [CommRing V]
variable {G : Over (Sp V)} [GrpObj G] [IsCommMonObj G]

theorem Formalism.L2.Pj.isComb_iff {m : ℕ} (ub : Fin m → (epsOver V V ⟶ G)) (a : Fin m → V) (W : tEpsG (𝟙 (Sp V)) ⟶ G) :
    ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsComb ub a (kapI ≫ W) ↔ W = combT (𝟙 (Sp V)) (fun i => kapSat ≫ ub i) a := by sorry
