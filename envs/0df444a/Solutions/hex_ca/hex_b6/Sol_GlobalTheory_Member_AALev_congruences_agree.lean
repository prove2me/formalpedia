-- Prove2me | solution 1 for GlobalTheory.Member.AALev.congruences_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:08:42.296219+00:00
-- url     : https://prove2.me/submissions/0bcc49a2-5cf7-486a-8ecd-5a9faecfbf08

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Theorems.hex_42.hex_01.Thm_GlobalTheory_Member_AALev_stab_iff
import Theorems.hex_b9.hex_d0.Thm_GlobalTheory_Member_AALev_cong_iff
import Theorems.hex_c6.hex_2e.Thm_GlobalTheory_Member_AALev_host_AA_ne_zero
import Theorems.hex_35.hex_dd.Thm_GlobalTheory_Member_AALev_latHat_eq
import Theorems.hex_8c.hex_72.Thm_GlobalTheory_Member_AALev_gLat_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
open GlobalTheory GlobalTheory.Member GlobalTheory.Member.AALev
open GlobalTheory.AdLat
open scoped nonZeroDivisors
namespace GlobalTheory.Member.AALev
theorem _root_.solution : ∀ (D : D7) (V : HSp D), ∀ k : GA D V, ((∀ z ∈ latGHat V 1, (finHom V k).1 *ᵥ z ∈ latGHat V 1) ↔ FinCong V 1 k) ∧ ∀ (M : ℕ) (I : Ideal (𝓞 D.host.E)), (∀ b ∈ I, ∀ z ∈ latHat V, ∃ y ∈ latHat V, (finHom V k).1 *ᵥ halfVec V b z - halfVec V b z = M • y) ↔ ∀ a ∈ I • latG V 1, ∃ w ∈ latGHat V 1, (finHom V k).1 *ᵥ finVec V a - finVec V a = M • w := by
  intro D V k
  have hG : latGHat V 1 = mulHat D.host.AA (hat D.host.F (latC V : Set (Fin V.rank → D.host.E))) := by
    unfold latGHat
    rw [gLat_one]
    rfl
  have hL : latG V 1 = Submodule.span (𝓞 D.host.E) {w | ∃ a : D.host.E, a ∈ D.host.AA ∧ ∃ v,
      fv D.host.F v ∈ hat D.host.F (latC V : Set (Fin V.rank → D.host.E)) ∧ w = a • v} := by
    unfold latG
    rw [gLat_one]
    rfl
  refine ⟨?_, fun M I => ?_⟩
  · unfold FinCong
    rw [hG, latHat_eq]
    exact stab_iff (latC V) (host_AA_ne_zero D) (Matrix.mulVecLin (finHom V k).1)
  · rw [hG, hL, latHat_eq]
    exact cong_iff (latC V) (host_AA_ne_zero D) (Matrix.mulVecLin (finHom V k).1 - LinearMap.id) M I
end GlobalTheory.Member.AALev
