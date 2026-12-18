-- Prove2me | Theorems.hex_01.hex_ee.Thm_UpperTheory_Lit_HoweDuality_locVp
-- name    : UpperTheory.Lit.HoweDuality.locVp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:34:57.335069+00:00
-- url     : https://prove2.me/theorems/01ee68bd-fa50-5cd1-909a-016fe9e7965c
-- title:
--   Howe Duality: loc Vp
-- statement:
--   The Howe Duality construction uses the loc Vp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/HoweDuality/HoweDualityUnramifiedAllPlaces.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/HoweDuality/HoweDualityUnramifiedAllPlaces.lean#L41-L51

import Mathlib
import Definitions.hex_6c.hex_f7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_Imports
import Definitions.hex_c2.hex_4c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RelStable
import Definitions.hex_e6.hex_57.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RadSph
import Definitions.hex_13.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RadIrr
import Definitions.hex_9e.hex_6a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_KerV
import Definitions.hex_3e.hex_14.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_KerVp
import Definitions.hex_25.hex_ca.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsFixedSum
import Definitions.hex_3e.hex_24.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDuality
import Definitions.hex_1f.hex_e5.Def_Development_WeilBound_ThetaLifts_SphericalSplitting_SphSplitGeo
import Definitions.hex_aa.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsIntertwining
import Definitions.hex_f9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGaussianKernel
import Definitions.hex_2e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleGeometryUnitaryStatement
import Definitions.hex_87.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsRealFiniteStatement
import Definitions.hex_ac.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_HoweDualityUnramifiedAllPlaces
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct
open scoped Matrix
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.HoweDuality
open GlobalTheory.HoweGlobalPair

theorem UpperTheory.Lit.HoweDuality.locVp {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {Bs : Base F E} {a a' : ℕ}
    {G : Geo σ a a'} {Xc : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {R : RealMaps F a a'} {Rf : FinMaps F a a'}
    (hM : IsMatched Bs G Xc om om' R Rf) (v : Pl F) :
    Stable (opFin om' v) (relFin om' v) ∧
      Rad (opFin om' v) (relFin om' v) (LinearMap.ker (Rf.p' v ∘ₗ (SB (Fin a' × Fin (a + a') → Fv F v)).subtype)) := by sorry
