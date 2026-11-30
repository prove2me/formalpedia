-- Prove2me | Theorems.hex_26.hex_49.Thm_Formalism_L2_Pj_coreJExists
-- name    : Formalism.L2.Pj.coreJExists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:44:57.03413+00:00
-- url     : https://prove2.me/theorems/2649ec60-d2b1-51cc-a467-a6eaf13f733f
-- title:
--   Pj: core JExists
-- statement:
--   The Pj construction uses the core JExists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FamilyUniformisationBasePointOrthogonal.lean#L803-L807
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FamilyUniformisationBasePointOrthogonal.lean#L803-L807

import Definitions.hex_59.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreExists
import Definitions.hex_e0.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadProofs
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_b6.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnitIndepOfCharts
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Theorems.hex_9d.hex_a9.Thm_Formalism_L2_Pj_datHolds
import Theorems.hex_0e.hex_4c.Thm_Formalism_L2_Pj_parameter_record_pq_pos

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
open MeasureTheory
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Pj.coreJExists (D : D7) (hF : OFull D) (hz : OZeta D) (hN1ab : N1ab) (hN1c : N1c)
    (chiW : ℕ → ((parameterOfRecord D hF hz (datHolds D) hN1ab).c.F →+* ℂ) → (AE D)ˣ →* Circle)
    (hRest : LawsJRest hN1c (parameterOfRecord D hF hz (datHolds D) hN1ab) (parameter_record_pq_pos D hF hz (datHolds D) hN1ab) chiW) :
    ∃ T : CoreJ D, LawsJ T := by sorry
