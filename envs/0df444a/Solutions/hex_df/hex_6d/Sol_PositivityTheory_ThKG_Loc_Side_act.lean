-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Side.act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:03:57.272562+00:00
-- url     : https://prove2.me/submissions/3ee9ff95-e3f1-4934-a1e8-e0366df01831

import Definitions.hex_19.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_UatClosure
import Definitions.hex_f2.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ISmulEqZero
import Theorems.hex_a8.hex_06.Thm_PositivityTheory_ThKG_Loc_admitted_upd
import Theorems.hex_80.hex_6c.Thm_PositivityTheory_ThKG_Loc_Side_std
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_29.hex_a5.Thm_PositivityTheory_ThKF_pureAct
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
variable {B : Base F E} {M : Model σ X W} {om : Rep σ X W} {P : Type} [AddCommGroup P] [Module ℂ P] {Q : Pl F → Type}
  [∀ v, AddCommGroup (Q v)] [∀ v, Module ℂ (Q v)] {pi : SInf F (Fin n × Fin d) →ₗ[ℂ] P} {p : ∀ v, Fl F v n d →ₗ[ℂ] Q v}
  {S : ∀ v : Pl F, Submodule ℂ (Fl F v n d)}
namespace PositivityTheory.ThKG.Loc
namespace Side
theorem _root_.solution (s : Side B M om pi p S) {φ} (h : admitted M S φ) (f : SInf F _) {v x y} (hx : x ∈ S v) {T}
    (a : Acts (evFin F v) T x y) : T (pure f (Function.update φ v x)) = pure f (Function.update φ v y) := by
  have h' := h.upd hx
  have := (pureAct F _ v T f _ (fun u => s.le u (h'.1 u)) (s.std h')).2.2 y (by rwa [Function.update_self])
  rwa [Function.update_idem] at this
end Side
end PositivityTheory.ThKG.Loc
