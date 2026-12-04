-- Prove2me | solution 1 for GlobalTheory.RowTie.Model.exists_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:42:13.793641+00:00
-- url     : https://prove2.me/submissions/222f7236-2c63-479a-9818-0e627654bf3e

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_0a.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotIsobaricRigid
import Theorems.hex_11.hex_dd.Thm_GlobalTheory_RowTie_Model_labTame
import Theorems.hex_2a.hex_6f.Thm_GlobalTheory_RowTie_Model_rankOneUnitary
import Theorems.hex_0b.hex_32.Thm_GlobalTheory_RowTie_Model_charLaws_of_tie
import Theorems.hex_1b.hex_34.Thm_GlobalTheory_RowTie_Model_isobaricRigid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowTie GlobalTheory.RowTie.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.ThetaExh
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
namespace GlobalTheory.RowTie.Model
theorem _root_.solution (H : Host R) (what₂ : Rows.Data R) (h : Examples₂.NHyp H what₂)
    (τ : ∀ k, Fb (H.g k) (H.g_prime k) →* ℂ) (γ : Fin 2 → PlE H → G H.E (Examples₂.ndToy H what₂ h).Om) :
    ∃ (A : NAut (Examples₂.ndToy H what₂ h)) (T : WDTie _ A), CharLaws _ A ∧ LabTame _ A ∧ RankOneUnitary T ∧
      IsobaricRigid _ A :=
  haveI : IsEmpty (Examples₂.ndToy H what₂ h).Loc := inferInstanceAs (IsEmpty Empty)
  ⟨wdAut _ (Examples₂.nautToy H what₂ h) τ γ, tie _ _ _ _, charLaws_of_tie (tie _ _ _ _),
    labTame _ _ _ _, rankOneUnitary _ _ _ _, isobaricRigid _ _ _ _⟩
end GlobalTheory.RowTie.Model
