-- Prove2me | Theorems.hex_29.hex_a2.Thm_CrystallinePoints_Pd_eq_one_of_isRep
-- name    : CrystallinePoints.Pd.eq_one_of_isRep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:30:43.018317+00:00
-- url     : https://prove2.me/theorems/29a2af7c-1a23-5d5a-b849-88204af84544
-- title:
--   Pd: eq one of is Rep
-- statement:
--   The Pd construction uses the eq one of is Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/EqOneOfIsRep.lean#L251-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/EqOneOfIsRep.lean#L251-L278

import Mathlib
import Definitions.hex_35.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineClassMemHodgeFiltrationOfCechRepZero
import Definitions.hex_27.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogChernCocycleContractionInvariantFieldTriviali
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_4e.hex_40.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_EqOneOfIsRep
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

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

theorem CrystallinePoints.Pd.eq_one_of_isRep [IsCommMonObj A] {L : LB A.left} (hL : L.IsLB) (hK : Out.KTriv A L) {v : epsR K ⟶ A}
    (hv : IsTangent v) {J : Type} (V : J → A.left.Opens) (hV : ⨆ j, V j = ⊤) (τ : J → L.ι)
    (hτ : ∀ j, V j ≤ L.U (τ j)) (c : Z1 (O (dp0 K) (A.hom ≫ 𝟙 (Sp K))))
    (hc : IsRep V c fun j j' ↦ dlog L v (τ j) (τ j')) (hF : H1.mk _ c ∈ F1 (A.hom ≫ 𝟙 (Sp K))) : v = 1 := by sorry
