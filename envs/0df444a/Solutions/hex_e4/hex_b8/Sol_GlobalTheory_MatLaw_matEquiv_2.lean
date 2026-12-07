-- Prove2me | solution 2 for GlobalTheory.MatLaw.matEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:13.599412+00:00
-- url     : https://prove2.me/submissions/d9294be8-b79b-4b1c-9f4c-2c500bab7bfc

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Theorems.hex_9d.hex_7a.Thm_GlobalTheory_MatLaw_xiEntry_invariant
import Theorems.hex_c7.hex_8a.Thm_GlobalTheory_MatLaw_xiEntry_law
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_eb.hex_f6.Thm_GlobalTheory_TopLaw_exists_pass
import Theorems.hex_f4.hex_7f.Thm_GlobalTheory_TopLaw_phiT_act
import Theorems.hex_f5.hex_da.Thm_GlobalTheory_TopLaw_smul_comp_smul
import Theorems.hex_2b.hex_c7.Thm_GlobalTheory_TopStep_tilOk_of_avoid
import Theorems.hex_46.hex_87.Thm_GlobalTheory_kerOf_gmap_frames
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep GlobalTheory.TopLaw
noncomputable section
open GlobalTheory GlobalTheory.MatLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
namespace GlobalTheory.MatLaw
theorem _root_.solution {u : Pr.Word} {T : ChTh W sel mu u m2} (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel)
    (hS : Pr.T u ∈ S ∧ ∀ i, Pr.g i ∈ S) (hL : L.Ok Ch sel mu cst G m2) (hT : ChTh.Ok (Ch := Ch) cst T) :
    MatEquiv W Ch sel mu cst L T := by
  intro i hi al be g g₁ p p'
  have hd := (tilOk_of_avoid (mu := mu) hPr hsel u hS).2.2
  obtain ⟨κ, a, hκ, ha, ea⟩ := exists_pass hd g p
  obtain ⟨κ', a', hκ', ha', ea'⟩ := exists_pass hd g₁ p'
  have key := GlobalTheory.kerOf_gmap_frames (T.th i) (Sall sel mu u) _ (cAof sel mu cst) (cBof sel mu cst u) _ _ _ _ (hT.th i hi.le) g.1 g₁.1
    p.deco.1.N (frsF sel mu p) p'.deco.1.N (frsF sel mu p') κ⁻¹ κ'⁻¹ (XiEntry Ch sel mu cst L i al be p p')
    (XiEntry Ch sel mu cst L i al be (g • p) (g₁ • p')) (((∏ P, a' P) * (∏ P, a P)⁻¹ : X.Kˣ) : X.K)
    ⟨p.deco.2.lat, p.deco.2.uni⟩ ⟨p'.deco.2.lat, p'.deco.2.uni⟩
    (xiEntry_invariant hPr hL hi al be p p') fun x =>
      xiEntry_law hX hPr hsel hL hi hκ hκ' ha ha' x (phiT_act _ _ _ _ _ _ _)
  unfold matK
  rw [funext hκ, funext hκ']
  refine key.trans ?_
  rw [ea, ea', mul_inv, ← map_inv (L.levG i al).chr, ← map_inv (L.levQ i al).chr]
  exact smul_comp_smul _ _ _ _ _
end GlobalTheory.MatLaw
