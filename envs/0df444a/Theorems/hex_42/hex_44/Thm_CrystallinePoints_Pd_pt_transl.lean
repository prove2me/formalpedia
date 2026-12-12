-- Prove2me | Theorems.hex_42.hex_44.Thm_CrystallinePoints_Pd_pt_transl
-- name    : CrystallinePoints.Pd.pt_transl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:18:02.807506+00:00
-- url     : https://prove2.me/theorems/4244a7e4-f692-583a-940c-2eab825b48e8
-- title:
--   Pd: pt transl
-- statement:
--   The Pd construction uses the pt transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/EqOneOfIsRep.lean#L137-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/EqOneOfIsRep.lean#L137-L168

import Mathlib
import Definitions.hex_35.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineClassMemHodgeFiltrationOfCechRepZero
import Definitions.hex_27.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogChernCocycleContractionInvariantFieldTriviali
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_4e.hex_40.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_EqOneOfIsRep
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_7b.hex_a2.Thm_GlobalTheory_SS_AmpCub_pt_transl
import Theorems.hex_61.hex_a0.Thm_GlobalTheory_SS_StrictGrp_pt_transl
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_3f.hex_e4.Thm_GlobalTheory_TranslMove_pt_transl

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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Published Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open CrystallinePoints CrystallinePoints.Pd
open GlobalTheory.Points GlobalTheory.CechKS.PrismDlog
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A]

theorem CrystallinePoints.Pd.pt_transl [IsCommMonObj A] (v : epsR K ⟶ A) (P : Pt (epsR K ⊗ A).hom) :
    P.x ≫ (lift (fst (epsR K) A ≫ v) (snd (epsR K) A) ≫ μ[A]).left =
      spMap (evEps _ (fstHomPt_sq P)) ≫ (sndPt P).trx v := by sorry
