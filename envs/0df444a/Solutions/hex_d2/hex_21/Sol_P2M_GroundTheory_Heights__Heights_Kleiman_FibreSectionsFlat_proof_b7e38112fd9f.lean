-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_FibreSectionsFlat_proof_b7e38112fd9f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:47:43.312242+00:00
-- url     : https://prove2.me/submissions/169272bc-69e9-4f96-b75b-795b7c0d5b2d

import Mathlib
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_bd.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsFibreSectionsFlat
import Definitions.hex_ec.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsGenericRestrLen
import Definitions.hex_a9.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsFibreRestrKer
import Definitions.hex_09.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsRestrQuotTorsionFree
import Definitions.hex_2f.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsDedekindFibreRank
import Definitions.hex_35.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExtendTwist
import Definitions.hex_31.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PFibreSectionsFlat
import Theorems.hex_81.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_homogeneousComponent_map_eq_c75b8e5ef470
import Theorems.hex_f9.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_of_map_mem_map_31a912463f73
import Theorems.hex_d6.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SubSystem_extend_twistSys_b6dc4fb6663d
import Theorems.hex_ce.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SubSystem_extend_twist_7faed6abc2ed
import Theorems.hex_99.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_primeOf_of_isHomogeneous_ce26327b239d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
open scoped Pointwise
noncomputable section
universe u w
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace FibreSectionsFlat
theorem _root_.solution (hG : GenericRestrLen.Statement.{u, w}) (hK : FibreRestrKer.Statement.{u, w})
    (hT : RestrQuotTorsionFree.Statement.{u, w}) (hR : DedekindFibreRank.Statement.{u, w})
    (hF : FiniteSections.Statement.{u, w}) : FibreSectionsFlat.Statement.{u, w} := by
  intro S _ _ F _ _ _ Ω _ _ _ _ N x L 𝔪 h𝔪 qq hq hconst e hsub

  have hhom : ∀ p ∈ qq, ∀ d : ℕ, homogeneousComponent d p ∈ qq := fun p hp d => by
    refine mem_of_map_mem_map (F := F) hq hconst ?_
    rw [← homogeneousComponent_map_eq]
    exact hsub.homog _ (Ideal.mem_map_of_mem _ hp) d
  have hx : x ≠ 0 := by
    obtain ⟨i, hi⟩ := hsub.relevant
    rintro rfl
    exact hi (hsub.le ((mem_primeOf_of_isHomogeneous (S := F) _ (isHomogeneous_X F i)).mpr (by simp)))
  filter_upwards [hK S F Ω N x L 𝔪 h𝔪 qq hq hconst e hsub] with c hc
  set Q : LineBundle S x := L.tensorProd (twistBundle S x (c : ℤ)) with hQdef
  have hQ : Q.toSubSystem = L.toSubSystem.twist (twistSys S x (c : ℤ)) := rfl

  rw [← SubSystem.extend_twistSys (S := S) (F := F) (c : ℤ), ← SubSystem.extend_twist, ← hQ,
    hG S F Ω N x Q.toSubSystem qq hhom]

  rw [← hQ] at hc
  rw [restrLen, hc]
  set A := Q.toSubSystem.secs
  set Bq := (Q.toSubSystem.twist (idealSys x qq)).secs
  set K := Bq.comap A.subtype
  have hcomap : (Bq ⊔ 𝔪 • A).comap A.subtype = K ⊔ 𝔪 • (⊤ : Submodule S A) := by
    apply Submodule.map_injective_of_injective A.injective_subtype
    rw [Submodule.map_comap_subtype, Submodule.map_sup, Submodule.map_comap_subtype, Submodule.map_smul'',
      Submodule.map_subtype_top, inf_comm, sup_comm, sup_inf_assoc_of_le _ (Submodule.smul_le_right),
      inf_comm, sup_comm]
  have hmap : (K ⊔ 𝔪 • (⊤ : Submodule S A)).map K.mkQ = 𝔪 • (⊤ : Submodule S (A ⧸ K)) := by
    rw [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ,
      Submodule.mkQ_map_self, bot_sup_eq]
  have hlen : Module.length S (A ⧸ (K ⊔ 𝔪 • (⊤ : Submodule S A))) =
      Module.length S ((A ⧸ K) ⧸ 𝔪 • (⊤ : Submodule S (A ⧸ K))) := by
    rw [← hmap]
    exact ((Submodule.quotientQuotientEquivQuotient K _ le_sup_left).length_eq).symm
  have : Module.Finite S A := (hF S Ω N x Q hx).1
  rw [hcomap, hlen, hR S (A ⧸ K) inferInstance (hT S F Ω N x Q qq hq hconst e hsub) 𝔪 h𝔪]
  simp
end FibreSectionsFlat
end GroundTheory.Heights₂.Heights.Kleiman
