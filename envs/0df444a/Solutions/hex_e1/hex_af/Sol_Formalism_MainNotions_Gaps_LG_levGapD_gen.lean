-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.levGapD_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:51:58.283153+00:00
-- url     : https://prove2.me/submissions/d26c6585-8d1f-4f38-9276-8409fde8c880

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ec.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapStab
import Definitions.hex_f0.hex_3e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapCls
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_26.hex_11.Def_Formalism_SharpRestriction_InertJacobiLevels_TrivialDatumMultiplicitySpaceSubsingleton
import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Theorems.hex_8e.hex_db.Thm_Formalism_MainNotions_Gaps_LG_Par_pz_fM
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab
open scoped TensorProduct
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution (D : D7) (pz : D.what₂.Word → 𝓞 D.host.E) (piG : Fin 2 → 𝓞 D.host.E)
    (hK : ∀ u, ((pz u : 𝓞 D.host.E) : D.host.E) ∈ D.host.K)
    (hpz : ∀ u, ((pz u : 𝓞 D.host.E) : D.host.E) * D.host.conj (pz u : D.host.E) = ((D.mem u).A.T : D.host.E))
    (hcong : ∀ u, (pz u - 1) ∈
      Ideal.span {((D.host.QS * D.host.q * D.host.d * (D.host.g 0 * D.host.g 1) ^ 2 : ℕ) : 𝓞 D.host.E)})
    (hpiK : ∀ i, ((piG i : 𝓞 D.host.E) : D.host.E) ∈ D.host.K)
    (hpiN : ∀ i, ((piG i : 𝓞 D.host.E) : D.host.E) * D.host.conj (piG i : D.host.E) = (D.host.g i : D.host.E))
    (ok : ∀ u, (parD D u (pz u) piG).AllOK (2 * D.R.f))
    (S : ∀ u, (parD D u (pz u) piG).Splits)
    (e : ∀ u, (D.mem u).C.cls 0 ≃ (parD D u (pz u) piG).Cls (S u))
    (hst : ∀ u c, Subsingleton ((D.mem u).C.stab 0 c))
    (hl : ∀ u c, (letI := D.host.cmStar; D.sp.crdLat0 (D.clsLat u 0 c)) =
      CS.globLat ((Quotient.out (e u c) : (parD D u (pz u) piG).GA) :
        GL (Fin D.R.k) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (parD D u (pz u) piG).Lb)
    (hTg : ∀ u i, Nat.Coprime (D.mem u).A.T (D.host.g i))
    (eT : ∀ u, (D.mem u).A.vT ≃ PlT D.host (D.mem u).A.T)
    (tau : ∀ u, D.what₂.places.Pl → ((D.mem u).A.vT ≃ D.what₂.Tau))
    (htau : ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w = (D.mem u).A.T → ∀ (v : (D.mem u).A.vT)
      (x : 𝓞 D.host.F), x ∈ (eT u v).1.asIdeal ↔
        (0 : WithTop ℤ) < D.what₂.places.val w (tauLL D (tau u w v) (algebraMap D.host.F D.host.E (x : D.host.F)))) :
    Nonempty (LevGapD D) := by
  letI := D.host.cmStar
  exact ⟨{
    lev := fun u => colLevel D.sp (D.mem u).C (D.mem u).A (D.clsLat u) (pz u) (fun i => D.host.conj (piG i : D.host.E))
      (S u) (e u) (hst u) (hl u) (ok u).lb (ok u).card (ok u).iw (ok u).cp (ok u).op (ok u).stab (hTg u)
      ((Nat.coprime_primes (D.host.g_prime 0) (D.host.g_prime 1)).2 D.host.g_ne) (D.host.g_prime 0)
    errX :=
      { piG := piG
        piG_K := hpiK
        piG_norm := hpiN
        piT := pz
        piT_K := hK
        piT_norm := hpz
        piT_cong := hcong
        vPl := fun u v => (eT u v).1
        vPl_inj := fun u a b h => (eT u).injective (Subtype.ext h)
        norm_mem_place_ideal := fun u v => (eT u v).2 }
    piG_lev := fun u i v h => (S u i v h).ori
    piT_lev := fun u v z hz y => by
      have hz' : z = (parD D u (pz u) piG).pzV (eT u v).1 := Subtype.ext hz
      rw [hz']
      exact (parD D u (pz u) piG).pz_fM _ y
    tau := tau
    tau_def := htau }⟩
end Formalism.MainNotions.Gaps.LG
