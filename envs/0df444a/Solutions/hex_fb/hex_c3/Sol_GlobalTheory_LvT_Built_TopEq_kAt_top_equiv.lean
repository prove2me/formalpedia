-- Prove2me | solution 1 for GlobalTheory.LvT.Built.TopEq.kAt_top_equiv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:07:01.025363+00:00
-- url     : https://prove2.me/submissions/4751c3ec-3086-440e-a10b-1006f9fd20fc

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Theorems.hex_46.hex_d2.Thm_Formalism_L2_Ker_muqTie_of_ok
import Theorems.hex_61.hex_9a.Thm_Formalism_L2_Ker_stepC_eq_stepT
import Theorems.hex_47.hex_27.Thm_GlobalTheory_Mem_Col2_PtAt_mem_ybSet
import Theorems.hex_0e.hex_b5.Thm_GlobalTheory_Mem_Col2_levGAt_of_le
import Theorems.hex_fb.hex_f6.Thm_GlobalTheory_Mem_Col2_levQAt_of_le
import Theorems.hex_7c.hex_34.Thm_GlobalTheory_Mem_Col2_topLev_levG_m_eq
import Theorems.hex_96.hex_92.Thm_GlobalTheory_Mem_Col2_topLev_levQ_m_eq
import Theorems.hex_eb.hex_f6.Thm_GlobalTheory_TopLaw_exists_pass
import Theorems.hex_f4.hex_7f.Thm_GlobalTheory_TopLaw_phiT_act
import Theorems.hex_f5.hex_da.Thm_GlobalTheory_TopLaw_smul_comp_smul
import Theorems.hex_2c.hex_1a.Thm_GlobalTheory_TopLaw_xiTop_law
import Theorems.hex_2b.hex_c7.Thm_GlobalTheory_TopStep_tilOk_of_avoid
import Theorems.hex_f0.hex_6f.Thm_GlobalTheory_TopXiInv_xiTop_invariant
import Theorems.hex_46.hex_87.Thm_GlobalTheory_kerOf_gmap_frames
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section YbEquiv
variable {X : Fields} {Pr : Primes X}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
end YbEquiv
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section YbEquiv
variable {X : Fields} {Pr : Primes X}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
end YbEquiv
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section YbEquiv
variable {X : Fields} {Pr : Primes X}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
end YbEquiv
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.TopStep
end GlobalTheory.TopStep
end
end
section
noncomputable section
namespace GlobalTheory.LvT.Built.TopEq
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
  {u : Pr.Word} {A : Amb X}
theorem kerOf_xiTop (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hS : Pr.T u ∈ S ∧ ∀ i, Pr.g i ∈ S)
    (hL : L.Ok Ch sel mu cst G m2) (hs : cst.sharp = true) {T : ChTh W sel mu u m2} (hT : ChTh.Ok (Ch := Ch) cst T)
    (al : L.β (m2 + 1)) (c : TopStep.TopDepth R cst.M) (g : FrmG (L.levG (m2 + 1) al) (L.levQ (m2 + 1) al))
    (g' : FrmG (TopStep.topLevG Ch (rPsymF (R := R) Ch)) (TopStep.topLevQ R sel mu c.pos)) (p : ChPt (R := R) sel mu u (m2 + 1))
    {Y : Set (Sp X.E (R.N (m2 + 1)))} (hY : Y ∈ ybSet sel mu cst p.deco.1.N) (p' : ChPt (R := R) sel mu u R.m) :
    kerOf T.top (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) (g • p).deco.1.N (frsF sel mu (g • p)) (g' • p').deco.1.N
        (frsF sel mu (g' • p')) (TopStep.XiTop Ch sel mu cst m2 (g • p) ((fun v => g.1.1 v) '' Y) (g' • p')) =
      frmRho (colValF W sel mu u R.m) _ _ g' ∘ₗ
        kerOf T.top (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) p.deco.1.N (frsF sel mu p) p'.deco.1.N (frsF sel mu p')
          (TopStep.XiTop Ch sel mu cst m2 p Y p') ∘ₗ frmRho (colValF W sel mu u (m2 + 1)) _ _ g⁻¹ := by
  have hY' : (fun v => g.1.1 v) '' Y ∈ ybSet sel mu cst (g • p).deco.1.N := (ybSet_gmap sel mu cst _ g.1.1 Y).2 hY
  have hd := (TopStep.tilOk_of_avoid (mu := mu) hPr hsel u hS).2.2
  obtain ⟨κ, a, hκ, ha, ea⟩ := TopLaw.exists_pass hd g p
  obtain ⟨κ', a', hκ', ha', ea'⟩ := TopLaw.exists_pass hd g' p'
  have key := GlobalTheory.kerOf_gmap_frames T.top (Sall sel mu u) _ (cAof sel mu cst) (cBof sel mu cst u) _ _ _ _
    hT.top g.1 g'.1 p.deco.1.N (frsF sel mu p) p'.deco.1.N (frsF sel mu p') κ⁻¹ κ'⁻¹ (TopStep.XiTop Ch sel mu cst m2 p Y p')
    (TopStep.XiTop Ch sel mu cst m2 (g • p) ((fun v => g.1.1 v) '' Y) (g' • p')) (((∏ P, a' P) * (∏ P, a P)⁻¹ : X.Kˣ) : X.K)
    ⟨p.deco.2.lat, p.deco.2.uni⟩ ⟨p'.deco.2.lat, p'.deco.2.uni⟩
    (GlobalTheory.TopXiInv.xiTop_invariant Ch sel mu cst m2 u hPr hL.hm hL.cst_ok hL.depthQ p Y p' hY) fun x =>
      TopLaw.xiTop_law c hX hPr hsel hL (Or.inr ⟨hs, rfl⟩) hY hY' hκ hκ' ha ha' x (TopLaw.phiT_act _ _ _ _ _ _ _)
  rw [funext hκ, funext hκ']
  refine key.trans ?_
  have ei : (∏ P, a P)⁻¹ = (L.levG (m2 + 1) al).chr g.2.1⁻¹ * (L.levQ (m2 + 1) al).chr g.2.2⁻¹ := by
    rw [ea, mul_inv, map_inv, map_inv]
  exact (congrArg (fun z : X.Kˣ => (z : X.K) • _) (congrArg₂ (· * ·) ea' ei)).trans (TopLaw.smul_comp_smul _ _ _ _ _)
end GlobalTheory.LvT.Built.TopEq
end
end
section
noncomputable section
namespace GlobalTheory.LvT.Built.TopEq
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
  {u : Pr.Word} {A : Amb X}
theorem ker_xiOver (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hS : Pr.T u ∈ S ∧ ∀ i, Pr.g i ∈ S)
    (hL : L.Ok Ch sel mu cst G m2) (hs : cst.sharp = true) (hT : ChTh.Ok (Ch := Ch) cst (chTh W Ch sel mu cst A u m2))
    {j : ℕ} (h : j = R.m) (al : L.β (m2 + 1)) {Λ : LevFam X.E X.K (R.N j) Pr.vGs}
    {Θ : LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K))}
    (hΛ : Λ = (topLev Ch sel mu cst (rPsymF (R := R) Ch)).levG j) (hΘ : Θ = (topLev Ch sel mu cst (rPsymF (R := R) Ch)).levQ j)
    (g : FrmG (L.levG (m2 + 1) al) (L.levQ (m2 + 1) al)) (g' : FrmG Λ Θ) (p : ChPt (R := R) sel mu u (m2 + 1))
    {Y : Set (Sp X.E (R.N (m2 + 1)))} (hY : Y ∈ ybSet sel mu cst p.deco.1.N) (p' : ChPt (R := R) sel mu u j) :
    GlobalTheory.KerT.ker W Ch sel mu cst A u (m2 + 1) j (g • p).deco.1.N (frsF sel mu (g • p)) (g' • p').deco.1.N (frsF sel mu (g' • p'))
                 (xiOver Ch sel mu cst m2 h (g • p) ((fun v => g.1.1 v) '' Y) (g' • p')) =
      frmRho (colValF W sel mu u j) _ _ g' ∘ₗ
        GlobalTheory.KerT.ker W Ch sel mu cst A u (m2 + 1) j p.deco.1.N (frsF sel mu p) p'.deco.1.N (frsF sel mu p')
          (xiOver Ch sel mu cst m2 h p Y p') ∘ₗ frmRho (colValF W sel mu u (m2 + 1)) _ _ g⁻¹ := by
  subst h
  obtain rfl := hΛ.trans (topLev_levG_m_eq Ch sel mu cst _)
  obtain rfl := hΘ.trans (topLev_levQ_m_eq Ch sel mu cst _)
  have e3 : (chTh W Ch sel mu cst A u m2).top = stepT W Ch sel mu cst A u (m2 + 1) (W.lamTrue u R.m) :=
    stepC_eq_stepT W Ch sel mu cst (muqTie_of_ok Ch sel mu cst L hL) A u (m2 + 1) (by have := hL.hm; omega) (W.lamTrue u R.m)
  have key := kerOf_xiTop hX hPr hsel hS hL hs hT al default g g' p hY p'
  rw [e3] at key
  exact key
end GlobalTheory.LvT.Built.TopEq
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
section UnfoldLast
variable {u : Pr.Word} {n : ℕ} {b : Idx sel mu L (n + 1)} {b' : Idx sel mu L (n + 1 + 1)} (h : n + 1 + 1 = R.m)
  (p : PtAt R sel mu cst u (n + 1)) (p' : PtAt R sel mu cst u (n + 1 + 1))
end UnfoldLast
end Chain
end GlobalTheory.Mem.Col2
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TopEq
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
  {u : Pr.Word} {A : Amb X}
theorem solution (X : Fields) (Pr : Primes X) (R : Ranks) (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ) (mu : Tup X.F X.E X.K S)
    (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))) (G : ChGlob X R.m) (m2 : ℕ)
    (u : Pr.Word) (i : ℕ) (A : Formalism.L2.Ker.Amb X) (hX : X.Ok) (hPr : Pr.Ok) (_hCh : Ch.Ok) (hsel : IsSel X sel)
    (hTS : Pr.T u ∈ S) (hg : ∀ k, Pr.g k ∈ S) (hL : L.Ok Ch sel mu cst G m2) (hs : cst.sharp = true)
    (hT : ChTh.Ok (Ch := Ch) cst (Formalism.L2.Ker.chTh W Ch sel mu cst A u m2)) (hi : i + 1 = R.m) b b'
    (g : (stepAt sel mu cst L (topLev Ch sel mu cst (rPsymF (R := R) Ch)) u i).G b)
    (g' : (stepAt sel mu cst L (topLev Ch sel mu cst (rPsymF (R := R) Ch)) u (i + 1)).G b')
    (d : (stepAt sel mu cst L (topLev Ch sel mu cst (rPsymF (R := R) Ch)) u i).D b)
    (d' : (stepAt sel mu cst L (topLev Ch sel mu cst (rPsymF (R := R) Ch)) u (i + 1)).D b') :
    kAt W Ch sel mu cst L A u i b b'
        (letI := (stepAt sel mu cst L (topLev Ch sel mu cst (rPsymF (R := R) Ch)) u i).actD b; g • d)
        (letI := (stepAt sel mu cst L (topLev Ch sel mu cst (rPsymF (R := R) Ch)) u (i + 1)).actD b'; g' • d') =
      (stepAt sel mu cst L (topLev Ch sel mu cst (rPsymF (R := R) Ch)) u (i + 1)).rho X.emb (W.lamTrue u (i + 1)) b' g' ∘ₗ
        kAt W Ch sel mu cst L A u i b b' d d' ∘ₗ
          (stepAt sel mu cst L (topLev Ch sel mu cst (rPsymF (R := R) Ch)) u i).rho X.emb (W.lamTrue u i) b g⁻¹ := by
  obtain rfl : i = m2 + 1 := by have := hL.hm; omega
  have hY := PtAt.mem_ybSet d hi
  unfold kAt
  rw [xiAt_last Ch sel mu cst L hi, xiAt_last Ch sel mu cst L hi]
  obtain ⟨_ | al, hb⟩ := b
  · exact absurd (hb.2 (by omega)) (by simp)
  exact ker_xiOver hX hPr hsel ⟨hTS, hg⟩ hL hs hT hi al (levGAt_of_le sel mu L _ hi.ge b') (levQAt_of_le sel mu L _ hi.ge b')
    g g' d.1.1 hY d'.1.1
