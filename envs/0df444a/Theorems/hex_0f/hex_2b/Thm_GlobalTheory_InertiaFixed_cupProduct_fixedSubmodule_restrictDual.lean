-- Prove2me | Theorems.hex_0f.hex_2b.Thm_GlobalTheory_InertiaFixed_cupProduct_fixedSubmodule_restrictDual
-- name    : GlobalTheory.InertiaFixed.cupProduct_fixedSubmodule_restrictDual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:01:51.524262+00:00
-- url     : https://prove2.me/theorems/0f2b9611-60e8-58ac-a598-6f3dd36b23c4
-- title:
--   Inertia Fixed: cup Product fixed Submodule restrict Dual
-- statement:
--   The Inertia Fixed construction uses the cup Product fixed Submodule restrict Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductFixedSubmoduleRestrictDual.lean#L128-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductFixedSubmoduleRestrictDual.lean#L128-L137

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_84.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedH1CardInvariantsStatement
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_79.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardKerMulCardEq
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductFixedSubmoduleRestrictDual
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_6a.hex_05.Thm_GlobalTheory_MemLoc_PdEx_fix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_42.hex_80.Thm_P2M_ReciprocityTheory_Gal_ContAction_comp__44f330b68efd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertiaFixed
open ReciprocityTheory.Gal
variable {R : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {D : Type} [Group D] [TopologicalSpace D]
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  (ρ : Representation R D M) (J : Subgroup D)
variable [hJ : J.Normal]

theorem GlobalTheory.InertiaFixed.cupProduct_fixedSubmodule_restrictDual (χ : D →* Rˣ) (h : ContAction ρ) (hN : ContAction (fixRep ρ J))
    (y : H1 (twDual χ ρ)) (x : H1 (fixRep ρ J)) :
    cupH1H1TwistedDual χ ρ (MonoidHom.id D) (h.comp' continuous_id) y
        (mapH1 (fixRep ρ J) ρ (fix ρ J).subtype continuous_of_discreteTopology (fun _ _ => rfl) x) =
      cupH1H1TwistedDual χ (fixRep ρ J) (MonoidHom.id D) (hN.comp' continuous_id)
        (mapH1 (twDual χ ρ) (twDual χ (fixRep ρ J)) (resD ρ J) continuous_of_discreteTopology
          (resD_equiv ρ J χ) y) x := by sorry
