-- Prove2me | Theorems.hex_0f.hex_44.Thm_Formalism_L2_Pj_fibre_uniformisation_level_two
-- name    : Formalism.L2.Pj.fibre_uniformisation_level_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:39:55.006252+00:00
-- url     : https://prove2.me/theorems/0f44428d-f249-52e5-a6ff-51e9623fb928
-- title:
--   Pj: fibre uniformisation level two
-- statement:
--   The Pj construction uses the fibre uniformisation level two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FibreUniformisationLevelTwo.lean#L495-L501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FibreUniformisationLevelTwo.lean#L495-L501

import Definitions.hex_df.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifLeaves
import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.Pj.fibre_uniformisation_level_two {hN : N1c} {Q : Par D} {hpq : ∀ j, 1 ≤ (Q.Dw j).p + (Q.Dw j).q} {j : ℕ} {hj : InR D j}
    {σ : Q.c.F →+* ℂ} {hσ : GoodEmb Q.c σ} {hR : RelabType Q.c σ (Q.Dw j)} {hM : ModelEx hN Q hpq j hj σ hσ hR}
    (hF : FrameEx hM) (hT : TanLin (Q.Xo j)) (hU : ExpUniq (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR))
    (hL : ExpLin (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR)) (hTE : ExpTan (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR))
    (hD : PerDom (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR) (modelsJ hM))
    (hFb : PerFib (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR) (modelsJ hM)) : FibreU (unfJ hF) := by sorry
