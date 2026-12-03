-- Prove2me | Theorems.hex_3a.hex_7e.Thm_Formalism_L2_G_Model_edgeLat_of_G
-- name    : Formalism.L2.G.Model.edgeLat_of_G
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:29:30.431746+00:00
-- url     : https://prove2.me/theorems/3a7e0532-913b-53e8-95de-25a29091f3ca
-- title:
--   Model: edge Lat of G
-- statement:
--   The Model construction uses the edge Lat of G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/EdgeLatOfG.lean#L11-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/EdgeLatOfG.lean#L11-L115

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_e6.hex_45.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_EdgeLatOfG
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems

theorem Formalism.L2.G.Model.edgeLat_of_G {p : ℕ} (G : GAtP p) (v : Fin G.P.nV) (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1))
    (g : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)) (hgE : IsEdgeBasis p G.P.r e g) :
    (∀ s, extO G.O (G.P.ι v) (G.P.σ v) s e.src = colSpan G.O (la_tw (G.P.ι v) (G.P.σ v) s g)) ∧
      (∀ s, LeAt p (G.P.ι v) (G.P.σ v) G.P.w s e =
        colSpan G.O (la_tw (G.P.ι v) (G.P.σ v) s g * lb_D (G.P.m + 1) G.P.r (algebraMap G.O G.Kf G.P.w))) ∧
      (∀ s, extO G.O (G.P.ι v) (G.P.σ v) s e.tgt =
        colSpan G.O (la_tw (G.P.ι v) (G.P.σ v) s g * lb_D (G.P.m + 1) G.P.r (algebraMap G.O G.Kf G.P.w) *
          lb_D (G.P.m + 1) G.P.r (algebraMap G.O G.Kf G.P.w))) := by sorry
