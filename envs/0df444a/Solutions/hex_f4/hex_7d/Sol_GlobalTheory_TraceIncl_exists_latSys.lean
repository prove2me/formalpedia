-- Prove2me | solution 1 for GlobalTheory.TraceIncl.exists_latSys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:46:13.845106+00:00
-- url     : https://prove2.me/submissions/8fa0dc92-2ae4-4636-a2c1-4ed458ab0609

import Mathlib
import Definitions.hex_27.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodLiftOnto
import Definitions.hex_83.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InjAndRatOfLi
import Definitions.hex_a6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpMSelfEqZero
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_07.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralEqSumOfSurjective
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueCharIsOfFinOrder
import Definitions.hex_9b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlDetEqOneOfMemUnip
import Definitions.hex_c8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodFormsCoordinateMapMemOfLiftsMem
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaKernelFiniteAdelicLawsStatement
import Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRangeSrcForm
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_68.hex_8d.Thm_Formalism_L2_Col_nabAtr_gmap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d3.hex_50.Thm_GlobalTheory_HLatMove_hLat_rat_mul_stab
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.OnTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling GlobalTheory.PresBasic
open GlobalTheory GlobalTheory.TraceIncl
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m) (t : T0)
variable {R i t}
namespace GlobalTheory.TraceIncl
theorem _root_.solution (hL : R.toLevCh.Is A.μ0) {gramR c0R c0L}
    (hT : Bridge.FamTie R.B R.pl (R.Sb : Set (Pl D.host.E)) R.Q (labLL D) (fun τ => Bridge.lamRdef (Ptw D) τ)
      (fun i τ => Bridge.lamLdef (Vc D i).rank ((i : ℕ) + 1) τ) gramR c0R c0L) :
    ∃ (e : (A.MtCSD i t).V ≃ₗ[D.what₂.LL] VsV D i D.what₂.LL) (r : _), (∀ x, (presV R i t).coef x = c0L i (e x)) ∧
      LatSys (presV R i t) r fun h => (nabAtr (labLL D) (lamV D i) (Bridge.hLat (Vc D i) h)).comap
        (e.toLinearMap.restrictScalars (𝓞 D.what₂.LL)) := by
  obtain ⟨e, -, h1, -, h2, -⟩ := hT.coefL i t
  choose γE hγ hl using GlobalTheory.HLatMove.hLat_rat_mul_stab (Vc D i) (R.βV i) (R.ΛV i) (hL.βV i)
  refine ⟨e, fun γ => e.symm.toLinearMap ∘ₗ rhoVr (labLL D) (lamV D i) (γE γ) ∘ₗ e.toLinearMap, h1, fun γ x => ?_,
    fun γ h j x hx => ?_, fun c => ?_⟩
  · refine (h1 _).trans (Eq.trans ?_ (congrArg _ (h1 x).symm))
    exact (congrArg (c0L i) (e.apply_symm_apply _)).trans ((hT.mapL i).1 γ _ (hγ γ) _)
  · change e (e.symm _) ∈ nabAtr (labLL D) (lamV D i) _
    rw [e.apply_symm_apply, hl γ h j (parLev_St j.2.1), Formalism.L2.Col.nabAtr_gmap, MulEquiv.apply_symm_apply]
    exact ⟨e x, hx, rfl⟩
  · have h3 := h2 c
    ext x
    change e x ∈ nabAtr (labLL D) (lamV D i) (Bridge.hLat (Vc D i) ((R.B.L i t).pres.y c)) ↔ _
    rw [← h3]
    exact ⟨fun ⟨y, hy, e'⟩ => e.injective e' ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
end GlobalTheory.TraceIncl
