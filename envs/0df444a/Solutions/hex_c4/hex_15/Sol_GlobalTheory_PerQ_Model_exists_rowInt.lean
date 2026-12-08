-- Prove2me | solution 1 for GlobalTheory.PerQ.Model.exists_rowInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:59:41.044476+00:00
-- url     : https://prove2.me/submissions/6f96a238-2eba-4bf6-8df0-5f5a815e4936

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
import Theorems.hex_7a.hex_4e.Thm_GlobalTheory_PerQ_Model_rowVal_rowForm_iff
import Theorems.hex_9f.hex_ce.Thm_GlobalTheory_PerQ_Model_span_toMtP
import Theorems.hex_02.hex_f1.Thm_GlobalTheory_PerQ_Model_rowVal_carrier
import Theorems.hex_b1.hex_21.Thm_GlobalTheory_PerQ_Model_exists_later
import Theorems.hex_94.hex_2d.Thm_GlobalTheory_PerQ_Model_rowInt_iff
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.KerRat
open GlobalTheory GlobalTheory.PerQ GlobalTheory.PerQ.Model
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws)
namespace GlobalTheory.PerQ.Model
theorem _root_.solution (h : I.Ok) (Z : TC.Later B (I.cols l)) :
    ∃ Z' : TC.Later B (I.cols l), RowInt I l Z' ∧ Z'.W.Amb = Z.W.Amb ∧ Z'.W.Drows = Z.W.Drows := by
  classical
  let f : ∀ a : (I.cols l).Tup, MtP (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) I.Ps B.embLL ≃ₗ[ℂ] Z.W.Amb a :=
    fun a => (mtE I l h B.u₀ a).trans (Z.W.eMtTw B.u₀ a)
  have hg : ∀ a : (I.cols l).Tup, ∃ s : Finset (Z.W.Amb a), Submodule.span ℂ (s : Set (Z.W.Amb a)) = ⊤ ∧
      ∀ v ∈ s, ∀ u, RowVal I l u a (mtE I l h u a ((f a).symm v)) := fun a => by
    have h1 := congrArg (Submodule.map (f a).toLinearMap) (span_toMtP I a)
    rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range] at h1
    obtain ⟨s, hs, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (h1 ▸ Module.Finite.fg_top)
    refine ⟨s, e.symm.trans h1, fun v hv u => ?_⟩
    obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hs hv
    rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact (rowVal_rowForm_iff I l h u a z.1).2 z.2
  choose s hs hv using hg
  obtain ⟨Z', hZ⟩ := exists_later I l Z (fun a => ⟨s a, hs a⟩) (fun u => (mtE I l h u I.mu0).symm.trans (f (I.cols l).mu0))
    (fun u a => (mtE I l h u a).symm.trans (f a))
  refine ⟨Z', (rowInt_iff I l Z').2 ?_, by rw [hZ]; rfl, by rw [hZ]; rfl⟩
  rw [hZ]
  exact ⟨fun u => rowVal_carrier I l Z u I.mu0 ⟨s _, hs _⟩ ((mtE I l h u I.mu0).symm.trans (f (I.cols l).mu0)) fun v h' => hv _ v h' u,
    fun u a => rowVal_carrier I l Z u a ⟨s a, hs a⟩ ((mtE I l h u a).symm.trans (f a)) fun v h' => hv a v h' u⟩
end GlobalTheory.PerQ.Model
