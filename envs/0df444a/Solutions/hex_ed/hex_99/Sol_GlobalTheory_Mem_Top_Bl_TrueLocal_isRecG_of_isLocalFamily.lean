-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.TrueLocal.isRecG_of_isLocalFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T08:09:57.54669+00:00
-- url     : https://prove2.me/submissions/be0ec754-0d6a-47b6-8814-f2965fb8ff60

import Mathlib
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTiedOfIsRecG
import Definitions.hex_ef.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConcrete
import Definitions.hex_97.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRecGOfIsLocalFamily
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_7d.hex_dc.Thm_Formalism_L2_G_CmpHyp0P_toHyp0
import Theorems.hex_f5.hex_cc.Thm_Formalism_L2_G_Cmp_CmpHyp0_toHyp
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_ce.hex_fd.Thm_Formalism_L2_G_isHyperbolicAt_rec_of_placeIdentification
import Theorems.hex_25.hex_a6.Thm_Formalism_L2_G_pos_C
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_a6.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_H0
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_74.hex_fa.Thm_GlobalTheory_Mem_LocalPack_Test_comparison_statements
import Theorems.hex_9b.hex_54.Thm_GlobalTheory_Mem_Top_Bl_LayerTwoModel_isRecG_retie
import Theorems.hex_cb.hex_e4.Thm_GlobalTheory_T_mem_localPlace_asIdeal_iff_val_pos
import Theorems.hex_a6.hex_8a.Thm_PI_TwNormLat_W_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.TrueLocal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms GlobalTheory.Mem.LocalPack GlobalTheory.Mem.ConcreteRecord
attribute [local instance] Formalism.BasicNotions.factResChar Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 32000000
namespace GlobalTheory.Mem.Top.Bl.TrueLocal
private theorem isRecG_core {sc : Scale} {D : D7} {L0 : LevelData D} {T : ∀ u : D.what₂.Word, Forms0 D u}
    (hJ : ∀ u, Joint0 L0 u (T u)) (hψ : ∀ u, LevelZeroCharacterRational T u)
    (I : ∀ u (w : D.what₂.places.Pl), GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) →
      LocId (L0 u) (D.what₂.places.resChar w) (nOrb (zH D.R.toFrame (hP D (D.what₂.places.resChar w))))
        (WQ (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w)))
        (QQ (D.what₂.places.resChar w) (nFr D (D.what₂.places.resChar w))))
    (ψ : _) (hP0 : packC D (fun u => L0 u) I ψ = packC D (fun u => L0 u) I ψ)
    (hd : ∀ u w h, ((gatOf D L0 I ψ sc) u w h).d = Module.finrank ℂ (D.mem u).A.Mu0)
    (B : GL (Fin D.R.k) D.host.E)
    (iK : ∀ u (w : D.what₂.places.Pl), GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) →
      KfRec D w (nFr D (D.what₂.places.resChar w)) →+* ℂ_[D.what₂.places.resChar w])
    (lam : ∀ u (w : D.what₂.places.Pl), GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) →
      (algebraicClosure ℚ ℂ) →+* ℂ_[D.what₂.places.resChar w])
    (hBs : Cmp.StdB D B)
    (hB : ∀ u w hg (w' : HeightOneSpectrum (𝓞 D.host.F)) (h : ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∈ w'.asIdeal),
      (I u w hg).fr w' h = bc (((RingHom.fst _ _).comp ((I u w hg).spl w' h).toRingHom).comp
        (inclE (F := D.host.F) (w'.adicCompletion D.host.F))) B)
    (hK : ∀ u w hg (z : D.what₂.LL), iK u w hg (embRec D w (nFr D (D.what₂.places.resChar w)) z) =
      lamV (lam u w hg) (D.what₂.embLL z))
    (hPos : ∀ u w hg, (packC D (fun u => L0 u) I ψ u w hg).posOK (iK u w hg) (lam u w hg))
    (hψ' : ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
      PsiTied (LL := D.what₂.LL) (O := ORec D w (nFr D (D.what₂.places.resChar w)))
        (Kf := KfRec D w (nFr D (D.what₂.places.resChar w)))
        ((T u).cls0).lev (L0 u) (D.what₂.places.resChar w) (rank_eq_first_level D.R) D.what₂.embLL
        (embRec D w (nFr D (D.what₂.places.resChar w))) (ψ u w hg)) :
    ∃ (Gt : GatTies (setGat D (gatOf D L0 I ψ sc) hd)) (c : LatCmp (setGat D (gatOf D L0 I ψ sc) hd)) (G : GroupCompatibilityAll (setGat D (gatOf D L0 I ψ sc) hd) Gt c),
      IsRecG sc (setGat D (gatOf D L0 I ψ sc) hd) Gt c G.herm G.forms ∧ (∀ u, G.herm.lev0 u = L0 u) ∧ (∀ u, G.forms u = forms0Set D (gatOf D L0 I ψ sc) hd (T u)) ∧
      ∀ u w hg (v : Fin ((setGat D (gatOf D L0 I ψ sc) hd).gat u w hg).P.nV) (s : Fin (((setGat D (gatOf D L0 I ψ sc) hd).gat u w hg).P.n' v)) (x : 𝓞 D.host.F),
        x ∈ ((G.herm.g u w hg).pl v).1.asIdeal ↔
          (0 : WithTop ℤ) < D.what₂.places.val w (tauLL (setGat D (gatOf D L0 I ψ sc) hd) (Gt.gat_pos u w hg ⟨v, s⟩)
            (algebraMap D.host.F D.host.E (x : D.host.F))) := by
  let H0 : Formalism.L2.Herm.Herm0 (recC D sc 1 (fun u => L0 u) I ψ hd) :=
    ⟨fun u => L0 u, levTieG D sc 1 (fun u => L0 u) (packC D (fun u => L0 u) I ψ) hd⟩
  let T' : ∀ u, Forms0 (recC D sc 1 (fun u => L0 u) I ψ hd) u := fun u => forms0Set D (gatOf D L0 I ψ sc) hd (T u)
  have CH := Test.comparison_statements D sc (fun u => L0 u) I ψ hd H0 (fun _ => rfl) T' B hBs hB iK lam hK hPos hJ hψ hψ'
  have hpos := fun u w hg v s x => pos_C D sc 1 (fun u => L0 u) I ψ hd H0 (fun _ => rfl) B hBs hB iK lam hK hPos u w hg v s x
  exact ⟨gatTiesC D sc 1 (fun u => L0 u) I ψ hd, _,
    groupCompatibilityOfRecursion D sc 1 (fun u => L0 u) I ψ hd H0 (fun _ => rfl) T' B hBs hB (CH.toHyp0 hpos).toHyp
      (fun u w h => isHyperbolicAt_rec_of_placeIdentification D u w h (I u w h)),
    LayerTwoModel.isRecG_retie ⟨D, fun u => L0 u, I, ψ, hd, H0, fun _ => rfl, T', B, hBs, hB, iK, lam, hK, hPos, CH, rfl⟩ _,
    fun _ => rfl, fun _ => rfl,
    fun u w hg v s x => GlobalTheory.T.mem_localPlace_asIdeal_iff_val_pos D sc 1 (fun u => L0 u) I ψ hd H0 (fun _ => rfl) B hBs hB iK lam hK hPos u w hg v s x⟩
set_option allowUnsafeReducibility true in
@[local instance_reducible]
theorem _root_.solution {sc : Scale} {D : D7} {L0 : LevelData D} {T : ∀ u : D.what₂.Word, Forms0 D u}
    (hJ : ∀ u, Joint0 L0 u (T u)) (hψ : ∀ u, LevelZeroCharacterRational T u) {g} (hd : ∀ u w h, (g u w h).d = Module.finrank ℂ (D.mem u).A.Mu0)
    (h : IsLocalFamily sc D L0 T g) :
    ∃ (Gt : GatTies (setGat D g hd)) (c : LatCmp (setGat D g hd)) (G : GroupCompatibilityAll (setGat D g hd) Gt c),
      IsRecG sc (setGat D g hd) Gt c G.herm G.forms ∧ (∀ u, G.herm.lev0 u = L0 u) ∧ (∀ u, G.forms u = forms0Set D g hd (T u)) ∧
      ∀ u w hg (v : Fin ((setGat D g hd).gat u w hg).P.nV) (s : Fin (((setGat D g hd).gat u w hg).P.n' v)) (x : 𝓞 D.host.F),
        x ∈ ((G.herm.g u w hg).pl v).1.asIdeal ↔
          (0 : WithTop ℤ) < D.what₂.places.val w (tauLL (setGat D g hd) (Gt.gat_pos u w hg ⟨v, s⟩)
            (algebraMap D.host.F D.host.E (x : D.host.F))) := by
  obtain ⟨I, ψ, B, iK, lam, hBs, hB, hK, hPos, hψ', rfl⟩ := h
  exact isRecG_core hJ hψ I ψ rfl hd B iK lam hBs hB hK hPos hψ'
end GlobalTheory.Mem.Top.Bl.TrueLocal
