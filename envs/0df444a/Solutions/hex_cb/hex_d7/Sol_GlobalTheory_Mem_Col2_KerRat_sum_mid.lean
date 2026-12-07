-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.sum_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:05.529977+00:00
-- url     : https://prove2.me/submissions/b2500c48-9e3d-4b80-9e94-5fb3f7411ce5

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowerEmbF
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RightTranslationActionApply
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Theorems.hex_d5.hex_a7.Thm_GlobalTheory_Mem_Col2_KerRat_sum_step
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_95.hex_ef.Thm_GlobalTheory_Mem_Col2_Idx_of_get
import Theorems.hex_47.hex_27.Thm_GlobalTheory_Mem_Col2_PtAt_mem_ybSet
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.KerRat
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.GO
open GlobalTheory.LvT.Built (kAt)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  (A : Amb X) {G : ChGlob X R.m} {m2 : ℕ} (u : Pr.Word)
variable (Tp : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K)))
variable {u Tp} (r : Reps sel mu cst L u Tp)
namespace GlobalTheory.Mem.Col2.KerRat
theorem _root_.solution {M : Type} [AddCommGroup M] [Module X.K M] (hL : L.Ok Ch sel mu cst G m2) (b : L.β (m2 + 1))
    (hY : YbHyp (R := R) sel mu cst L u m2 b) (hC : (cplGSD (midGSD W sel mu L u m2 b) (ybCpl W sel mu cst L u m2 b hY)).Ok)
    {i : Fintype (GStep.Cl (r.step (m2 + 1)))} (F : GStep.Cl (r.step (m2 + 1)) → M)
    (f : (cplGSD (midGSD W sel mu L u m2 b) (ybCpl W sel mu cst L u m2 b hY)).D → M)
    (e : ∀ c h, F c = f ⟨(GStep.rep (r.step (m2 + 1)) c).1, h⟩)
    (hf : ∀ (g : (cplGSD (midGSD W sel mu L u m2 b) (ybCpl W sel mu cst L u m2 b hY)).G) d,
      f (letI := (cplGSD (midGSD W sel mu L u m2 b) (ybCpl W sel mu cst L u m2 b hY)).actD; g • d) = f d) :
    ∑ c, ((Nat.card (GStep.Stab (r.step (m2 + 1)) c) : ℕ) : X.K)⁻¹ • F c =
      (cplGSD (midGSD W sel mu L u m2 b) (ybCpl W sel mu cst L u m2 b hY)).csOf hC (GSD.outSec _) f := by
  have hm := hL.hm
  have hj : m2 + 1 < R.m := by omega
  let ε : Unit ≃ Idx sel mu L (m2 + 1) := ⟨fun _ => Idx.of b hj, fun _ => (), fun _ => rfl, fun b' => by
    obtain ⟨b₀, h₀⟩ := hL.last_uniq
    show Idx.of b hj = b'
    rw [← Idx.of_get b' hj hj, h₀ (b'.get hj), h₀ b]⟩
  refine (sum_step (r.step (m2 + 1)) ε
    (fun _ => cplGSD (midGSD W sel mu L u m2 b) (ybCpl W sel mu cst L u m2 b hY)) (fun _ => hC)
    (fun _ p => ⟨p.1, PtAt.mem_ybSet p hm.symm⟩)
    (fun _ q => ⟨⟨q.1, by rw [ysAt_ys_of_eq sel mu cst hm.symm]; exact q.2⟩, rfl⟩)
    (fun _ g _ => ⟨g, rfl⟩) (fun _ g d e h => ⟨g, Subtype.ext (congrArg (fun p : (ybCpl W sel mu cst L u m2 b hY).Pts => p.1) h)⟩)
    (fun _ d => congrArg (fun H : Subgroup (FrmG (L.levG (m2 + 1) b) (L.levQ (m2 + 1) b)) => Nat.card H)
      (Subgroup.ext fun g => ⟨fun h => Subtype.ext (congrArg (fun p : PtAt R sel mu cst u (m2 + 1) => p.1) h),
        fun h => Subtype.ext (congrArg (fun p : (ybCpl W sel mu cst L u m2 b hY).Pts => p.1) h)⟩))
    F (fun _ => f) (fun _ q => e _ _) fun _ => hf).trans (Fintype.sum_unique _)
end GlobalTheory.Mem.Col2.KerRat
