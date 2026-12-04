-- Prove2me | solution 1 for GlobalTheory.RationalValues.placeEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:29:09.49054+00:00
-- url     : https://prove2.me/submissions/21de2129-c42a-4cd0-9302-5a01f68b4a2c

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Theorems.hex_3a.hex_b4.Thm_GlobalTheory_RationalValues_type_mem
import Theorems.hex_52.hex_29.Thm_GlobalTheory_RationalValues_placeEx_of_type_mem
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_RationalValues_chiVal_of_chiW
import Theorems.hex_fd.hex_38.Thm_GlobalTheory_RationalValues_xiR_mem
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.RationalValues
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
  Formalism.L2.Host Formalism.L2.Col
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.RationalValues
theorem _root_.solution (i : Fin D.R.m) {K' : Type} [Field K'] (jL : D.what₂.LL →+* K') (σ' : K' →+* ℂ) (t : T0)
    {Cl : Type} [Fintype Cl] (h : Cl → GA D (Vc D i)) (c0' : VsV D i K' →ₛₗ[σ'] (R.cV i).W) {gramR c0R c0L}
    (hj : R.models_jV)
    (hT : Bridge.FamTie R.B R.pl (R.Sb : Set (Pl D.host.E)) R.Q (labLL D) (fun τ => Bridge.lamRdef (Ptw D) τ)
      (fun i τ => Bridge.lamLdef (Vc D i).rank ((i : ℕ) + 1) τ) gramR c0R c0L)
    (hc : CoefficientBaseChange R i jL σ' (c0L i) c0')
    (hL : R.toLevCh.Is A.μ0) (hW : R.grp_chiW) (hon : R.fam_pl_onto) (hmu : R.fam_muVal) :
    PlaceEx R i t h c0' := by
  have h0 : CoefficientBaseChange R i (RingHom.id _) D.what₂.embLL (c0L i) (c0L i) := fun v => ⟨v, (MvPolynomial.map_id _).symm, rfl⟩
  have h1 := placeEx_of_type_mem R i (RingHom.id _) D.what₂.embLL t h (c0L i) hj hT h0
    (type_mem R i t _ (chiVal_of_chiW R hW i) (xiR_mem R hL hon hmu hT.ok i t))
  intro x₀
  obtain ⟨x, hx⟩ := h1 x₀
  choose y _ hy using hc
  exact ⟨fun k => y (x k), fun k => (hx k).trans (hy _).symm⟩
end GlobalTheory.RationalValues
