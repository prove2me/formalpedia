-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_intFl_blockPermute_d85890ec72da
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:21:30.53595+00:00
-- url     : https://prove2.me/submissions/810fe8fc-35fe-4aa2-b909-c5b528fff4c9

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_77.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PDegAntisym
import Theorems.hex_4b.hex_17.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagIntegralPermute_full_910439be4ca4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
theorem solution (d : IndexData) (w : Fin d.f → Equiv.Perm (Fin d.N)) (H : XPoly d) :
    intFl d (RestTerms.blockPermute d.f d.N w H) = RestTerms.blockSign d.f d.N w * intFl d H := by
  simp only [intFl, LinearMap.smul_apply, flagIntegralLin, LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul, RestTerms.FlagIntegralPermute.full d.f d.N w H]
  ring
