-- Prove2me | solution 1 for GlobalTheory.ChainPts.SysB.RingAct.map_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T01:39:17.969487+00:00
-- url     : https://prove2.me/submissions/553a7d70-3fe0-47e6-9573-599bca776b6d

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_27.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarSmulDualVec
import Theorems.hex_bc.hex_05.Thm_GlobalTheory_ChainPts_SysB_RingAct_smul_top_of_isUnit
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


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
open CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec EF_dualVec)
open GlobalTheory.RingChain
open GlobalTheory.PDivGroup GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingAct
variable {p h o : ℕ} {A : Type} [CommRing A] {π : A} {γ : ℕ → A} {Lie Om : Type} [AddCommGroup Lie] [Module A Lie]
  [AddCommGroup Om] [Module A Om]
namespace GlobalTheory.ChainPts.SysB.RingAct
theorem _root_.solution (C : RChain p A h o π γ Lie Om) (hp : IsUnit (p : A)) (hπ : π ∣ (p : A))
    (M : Matrix (Fin h) (Fin h) ℤ) (l : Lie → Lie) (m : Om → Om) : C.Map C (RingHom.id A) M l m := by
  have hb : baseOf π h = ⊤ := smul_top_of_isUnit (isUnit_of_dvd_unit hπ hp)
  have hq : ∀ n, Subsingleton (Qt (C.L n) (baseOf π h)) := fun n =>
    Submodule.Quotient.subsingleton_iff.2 (by rw [hb, Submodule.comap_top])
  haveI : Subsingleton (Lie ⧸ (p : A) • (⊤ : Submodule A Lie)) :=
    Submodule.Quotient.subsingleton_iff.2 (smul_top_of_isUnit hp)
  haveI : Subsingleton (Qt (C.L 0) (baseOf π h) ⧸ LinearMap.range C.j) :=
    (Submodule.Quotient.mk_surjective _).subsingleton
  exact ⟨fun n x _ => C.base_le n (hb ▸ trivial), fun _ _ _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩
end GlobalTheory.ChainPts.SysB.RingAct
